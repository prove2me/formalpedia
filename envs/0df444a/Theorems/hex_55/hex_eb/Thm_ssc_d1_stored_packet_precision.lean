-- Prove2me | Theorems.hex_55.hex_eb.Thm_ssc_d1_stored_packet_precision
-- name    : ssc_d1_stored_packet_precision
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:13.0956+00:00
-- url     : https://prove2.me/theorems/55eb8929-0be4-52fb-b0db-bea61dc192e6
-- title:
--   An immutable packet table supplies its vertex entry at every later precision
-- statement:
--   For the matrix and tile coefficients actually computed at a recursive sample, evaluating the stored packet once at its creation precision yields its correct dense coordinates. Casting their integer representatives to any later modulus returns exactly the frozen vertex entry.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, retained packet evaluation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_3a.hex_31.Def_SscPacketNumbering
import Definitions.hex_15.hex_fe.Def_SscArrayTree

theorem ssc_d1_stored_packet_precision {f : Polynomial ℤ} (mon : f.Monic) (d k p : ℕ) (degree : f.natDegree=d+1) (hp : 0<p)
    (low : Vector (ZMod (2^p)) (d+1)) (coeff : ∀ i : Fin (d+1), low.get i=(f.coeff i.val : ZMod (2^p)))
    {K : Type} [Fintype K] [DecidableEq K] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (shift : Ssc.D1.Grid a) (point : Ssc.D1.SampleBlock d k p) (g : Fin r) (packet : K)
    (β : Ssc.D1.ModeCode (L.counts p) p) (args : List Bool) :
    let ops := Ssc.D1.RingCode.tower (t:=k) p low
    let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=k) f p
    let scalar := Ssc.D1.RingCode.towerScalar (t:=k) low
    let W := L.matrixCode ops p scalar shift point
    let Q := L.rowCode ops p scalar (fun j => scalar (j:ZMod (2^p))) shift point
    let table := L.numberedPacket ops (fun j=>scalar (j:ZMod (2^p))) W Q g packet β
    let result := ops.packetAt (scalar 1) table args
    let original := L.packetScalar (fun e j=>read (W e j)) (fun e t j=>read (Q e t j)) g β packet (L.packetCode g packet args)
    read result=original ∧ ∀ v (j : Fin (k+1)) (i : Fin (d+1)),
      Ssc.D1.towerCoordinate (mon.map _) (k+1) (Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f (k+1)
        (Ssc.D1.freezeEntry mon (k+1) p original)) j.val i.val =
          (((result.get j).get i).val : ZMod (2^v)) := by sorry
