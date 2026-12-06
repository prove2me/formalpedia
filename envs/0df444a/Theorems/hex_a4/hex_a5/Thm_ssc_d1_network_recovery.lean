-- Prove2me | Theorems.hex_a4.hex_a5.Thm_ssc_d1_network_recovery
-- name    : ssc_d1_network_recovery
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:15.229625+00:00
-- url     : https://prove2.me/theorems/a4a59423-89ea-5f51-b8c0-b4fa89508f88
-- title:
--   Exact recursive contraction and Hermite recovery on the ordered child graphs
-- statement:
--   Every active finite-ring sample is a depth-first sum of products of actual smaller group network contractions, with inherited ordered vertex entries and packet tensors on their own ports. Recombining these samples by interpolation recovers every parent coefficient. Inactive samples can be identically zero.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, recursive contraction and recovery. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_5c.hex_c1.Def_SscPackedRecovery
import Definitions.hex_57.hex_e5.Def_SscChildNetwork

theorem ssc_d1_network_recovery {K : Type} [Fintype K] [DecidableEq K] {a M e r l h : ℕ}
    (he : 0<e) (u p ell : ℕ) (hu : 0<u) (uM : u≤M) (ua : u≤a) (hp : 0<p) (hell : 0<ell)
    (f : Polynomial ℤ) (mon : f.Monic) (degree : f.natDegree=e) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (place : Fin M → K × Fin (2^a)) (inj : Function.Injective place) (symbols : Fin a → K → Fin r × Fin r)
    (lv : Fin a → Fin l → Fin r) (rv : Fin a → Fin h → Fin r)
    (lp : Fin l → List (Fin M)) (rp : Fin h → List (Fin M))
    (le : Fin l → List Bool → Ssc.D1.integralTower f ell) (re : Fin h → List Bool → Ssc.D1.integralTower f ell)
    (rowPorts : ∀ (i : Fin a) v, ∀ j∈lp v, (Ssc.D1.tileGroups (symbols i) (Ssc.D1.tileAt place i.val j)).1=lv i v)
    (colPorts : ∀ (i : Fin a) v, ∀ j∈rp v, (Ssc.D1.tileGroups (symbols i) (Ssc.D1.tileAt place i.val j)).2=rv i v)
    (words : Finset (Fin e → Bool)) (enough : M*(2*2^a-1)<words.card) :
    let v : Ssc.D1.Grid a → ℕ := Ssc.D1.nodePrecision u M p
    ∃ samples : ∀ t : Ssc.D1.Grid a, Ssc.D1.modularTower f ell (v t) → Ssc.D1.modularTower f ell (v t),
      (∀ t, ¬Ssc.D1.activeShift u t → ∀ z, samples t z=0) ∧
      (∀ t (act : Ssc.D1.activeShift u t) z,
        let L := Ssc.D1.nodeLayout place symbols ua t act
        let W := Ssc.D1.portWeight (Ssc.D1.scalarToSample f ell (v t)) place t z
        let reduce := Ssc.D1.towerTransfer (Ssc.D1.residueHom (v t)) f ell
        ∃ Q : Fin M → L.Addresses → ℕ → Ssc.D1.modularTower f ell (v t),
          (∀ i T, (place i).1≠T.1 ∨ L.rowSide i≠(L.endpoints T).1 ∨ L.rowSide i=(L.endpoints T).2 → ∀ b, Q i T b=0) ∧
          samples t z=L.networkSum (v t) W Q (lv L.coord) (rv L.coord) lp rp (rowPorts L.coord) (colPorts L.coord)
            (Ssc.D1.reduceEntry reduce le) (Ssc.D1.reduceEntry reduce re)) ∧
      ∀ j i, Ssc.D1.recoverResidues u M p (Ssc.D1.centeredGridRep (Ssc.D1.packetCenter a))
        (Ssc.D1.readJetResidues u M p ell mon (fun t => Ssc.D1.sampleInterpolant words f ell (v t) (samples t)) j i) =
        Ssc.D1.towerCoordinate (mon.map _) ell (Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f ell
          (Finset.univ.sum (fun x => Ssc.D1.vertexProduct lp le x*Ssc.D1.vertexProduct rp re x))) j i := by sorry
