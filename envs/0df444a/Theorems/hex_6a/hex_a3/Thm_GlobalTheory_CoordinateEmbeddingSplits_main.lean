-- Prove2me | Theorems.hex_6a.hex_a3.Thm_GlobalTheory_CoordinateEmbeddingSplits_main
-- name    : GlobalTheory.CoordinateEmbeddingSplits.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:06:13.423142+00:00
-- url     : https://prove2.me/theorems/6aa3a626-8236-5226-a1ee-4c90f081cffc
-- title:
--   Coordinate Embedding Splits: main
-- statement:
--   The Coordinate Embedding Splits construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousOfMem.lean#L170-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousOfMem.lean#L170-L178

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CoordinateEmbeddingSplits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CoordinateEmbeddingSplits.main (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) :
    (∀ p ∈ Algebra.adjoin ℂ (coeffs E n), Continuous p) ∧
    (∀ p ∈ Algebra.adjoin ℂ (coeffs E n), star p ∈ Algebra.adjoin ℂ (coeffs E n)) ∧
    (∀ x y : infU E n, x ≠ y → ∃ p ∈ Algebra.adjoin ℂ (coeffs E n), p x ≠ p y) ∧
    (∀ p ∈ Algebra.adjoin ℂ (coeffs E n), (fun x => p x⁻¹) ∈ Algebra.adjoin ℂ (coeffs E n)) ∧
    ∀ p ∈ Algebra.adjoin ℂ (coeffs E n), ∃ (m : ℕ) (a b : Fin m → infU E n → ℂ),
      (∀ i, a i ∈ Algebra.adjoin ℂ (coeffs E n) ∧ b i ∈ Algebra.adjoin ℂ (coeffs E n)) ∧
        ∀ x k : infU E n, p (x * k) = ∑ i, a i x * b i k := by sorry
