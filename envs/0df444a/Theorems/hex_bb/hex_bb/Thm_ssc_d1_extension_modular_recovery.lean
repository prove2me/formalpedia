-- Prove2me | Theorems.hex_bb.hex_bb.Thm_ssc_d1_extension_modular_recovery
-- name    : ssc_d1_extension_modular_recovery
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:21.297654+00:00
-- url     : https://prove2.me/theorems/bbbb12e8-b33a-5760-9716-ee1ca11face7
-- title:
--   Tapered Hermite reconstruction returns the exact residue in each extension coordinate
-- statement:
--   When the supplied integral Taylor coefficients agree modulo the prescribed node precisions, rational reconstruction is integral and computes exactly the target residue modulo two to the p in every coordinate of the truncated coefficient algebra.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, exact residue reconstruction. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_20.hex_49.Def_SscTowerJets
import Definitions.hex_92.hex_ea.Def_SscResidues

theorem ssc_d1_extension_modular_recovery {a : ℕ} (u M p : ℕ) (hu : 0 < u) (uM : u ≤ M) (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ z, (rep z : Ssc.D1.Grid a)=z) {f : Polynomial ℚ} (mon : f.Monic) (ell j i : ℕ)
    (F : Polynomial (Ssc.D1.CoefficientTower f ell)) (degree : F.natDegree ≤ M*(2*2^a-1))
    (data : Ssc.D1.Grid a → Polynomial (Ssc.D1.CoefficientTower f ell)) :
    let h := (3*M+u-1)/u
    let order := fun t => h*(u-Ssc.D1.gridLevel t)
    let D := fun t => 2^(a-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0 < order t)
    let coord := Ssc.D1.coordinateLinear mon ell j i
    let shift := fun t => Polynomial.C (rep t:ℚ)+Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X
    coord (F.eval 0) ∈ Ssc.D1.dyadicIntegers →
    (∀ t ∈ nodes, ∀ k < order t, Ssc.D1.sameResidue (p+8*h*D t+8*M*(a+1))
      (coord ((data t).coeff k)) (coord ((F.comp ((shift t).map (algebraMap ℚ _))).coeff k))) →
    Ssc.D1.sameResidue p (Ssc.D1.recoverLocalJets rep u h (fun t => Ssc.D1.projectPolynomial coord (data t)))
      (coord (F.eval 0)) := by sorry
