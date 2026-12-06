-- Prove2me | Theorems.hex_92.hex_ad.Thm_ssc_d1_machine_packet_frozen
-- name    : ssc_d1_machine_packet_frozen
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:06.74049+00:00
-- url     : https://prove2.me/theorems/92adc73a-dad3-5aae-9a4b-306fc63d56f1
-- title:
--   Evaluate and lift a stored packet
-- statement:
--   Compute a packet in the coefficient ring at its birth, then transfer its frozen coordinates to the requested precision.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c0.hex_7e.Def_SscPacketConvert

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open Ssc.D1.PacketTerm Ssc.D1.PacketCallback
open OAI.Algorithms.SubexponentialSAT

theorem ssc_d1_machine_packet_frozen : ∃ D : ℕ,
    ∀ {f : Polynomial ℤ} (mon : f.Monic) (d k p q m : ℕ) (dim : f.natDegree=d+1)
    (low : Vector (ZMod (2^(p+1))) (d+1)) (coef : ∀i : Fin (d+1),low.get i=(f.coeff i.val:ZMod (2^(p+1))))
    (T : PacketTable (SampleBlock d k (p+1)) m) (bits rest : List Bool) (s : Store PacketConvert.Size) (B : ℕ),
    let ops := RingCode.tower (t:=k) (p+1) low
    let one := RingCode.towerScalar (t:=k) low 1
    let c := TapeCodec.block d k (p+1)
    let K := CoefficientMachine.tower
    let params := CoefficientMachine.parameters d k (p+1) low
    let value := freezeEntry mon (k+1) (p+1) (RingCode.decodeTower f (p+1) (ops.packetAt one T bits))
    2≤B → Fits s B →
    PacketTerm.Frame (w:=(k+1)*((d+1)*(p+1))) (m:=m) K params ops c one bits ((s ∘ PacketConvert.sub) ∘ bank 139) →
    s (PacketConvert.io 0)=(TapeCodec.packet c m).write T++rest →
    (s (PacketConvert.slots 1)).length=p+1 → (s (PacketConvert.slots 2)).length=q →
    (s (PacketConvert.slots 4)).length=(k+1)*(d+1) →
    ∃ (n : ℕ) (out : Store PacketConvert.Size), n≤B^D*2^(choiceBits T.rows.length m) ∧
      PacketConvert.routine.Returns (B^D) (ListRegisterProgram.wordStore s) n (ListRegisterProgram.wordStore out) ∧
      out (PacketConvert.io 0)=rest ∧ out (PacketConvert.slots 5)=(TapeCodec.block d k q).write
        (RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) value)) := by sorry
