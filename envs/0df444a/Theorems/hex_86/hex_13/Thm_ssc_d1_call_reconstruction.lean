-- Prove2me | Theorems.hex_86.hex_13.Thm_ssc_d1_call_reconstruction
-- name    : ssc_d1_call_reconstruction
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:36.835049+00:00
-- url     : https://prove2.me/theorems/8613f47b-2b39-5ec9-9200-bb10eb6dfb0a
-- title:
--   One call reconstructs the actual contraction from its finite-precision local Taylor polynomials
-- statement:
--   For the centered Cauchy deformation of the input tensors, integral local Taylor polynomials exist at all nodes with the required degree bound. Reading their residues in the actual node-specific coefficient towers and applying finite reconstruction yields every coordinate of the original contraction modulo its requested precision.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemmas D.4 and D.5, reconstruction in one call. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_f0.hex_38.Def_SscCallRecovery

theorem ssc_d1_call_reconstruction {a M : ℕ} (u p ell : ℕ) (hu : 0<u) (uM : u≤M)
    (f : Polynomial ℤ) (mon : f.Monic) (b : Ssc.D1.Grid a)
    (slot : Fin M → Fin M → Option (Ssc.D1.Grid a)) (diag : ∀ i j, slot i j=some b ↔ i=j)
    (left right : (Fin M → Bool) → Ssc.D1.integralTower f ell) :
    let toQ := Ssc.D1.towerTransfer Ssc.D1.dyadicIntegers.subtype f ell
    let toMod := fun v => Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f ell
    let F := Ssc.D1.callPolynomial b slot (toQ ∘ left) (toQ ∘ right)
    let active := (Finset.univ.erase 0).filter (fun t : Ssc.D1.Grid a => 0 < (3*M+u-1)/u*(u-Ssc.D1.gridLevel t))
    ∃ localJets : Ssc.D1.Grid a → Polynomial (Ssc.D1.integralTower f ell),
      (∀ t, (localJets t).natDegree ≤ M*(2*2^a-1) ∧ (localJets t).map toQ =
        F.comp ((Polynomial.C (Ssc.D1.centeredGridRep b t:ℚ) +
          Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X).map (algebraMap ℚ _))) ∧
      ∀ jets : ∀ t, Polynomial (Ssc.D1.modularTower f ell (Ssc.D1.nodePrecision u M p t)),
      (∀ t ∈ active, jets t=(localJets t).map (toMod (Ssc.D1.nodePrecision u M p t))) →
      ∀ j i, Ssc.D1.recoverResidues u M p (Ssc.D1.centeredGridRep b)
        (Ssc.D1.readJetResidues u M p ell mon jets j i) =
        Ssc.D1.towerCoordinate (mon.map _) ell
          (toMod p (Finset.univ.sum (fun x => left x*right x))) j i := by sorry
