-- Prove2me | Theorems.hex_c9.hex_e7.Thm_GlobalTheory_eq_zero_of_mem_closure_span_of_inner_eq_zero
-- name    : GlobalTheory.eq_zero_of_mem_closure_span_of_inner_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:45:19.438435+00:00
-- url     : https://prove2.me/theorems/c9e728ac-b2d4-5867-b829-d08877a494c6
-- title:
--   Global Theory: eq zero of mem closure span of inner eq zero
-- statement:
--   The Global Theory construction uses the eq zero of mem closure span of inner eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEquivariantMultilinearOfMatrixCoeffEqUnita.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEquivariantMultilinearOfMatrixCoeffEqUnita.lean#L10-L22

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_b0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivariantMultilinearOfMatrixCoeffEqUnita
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory

theorem GlobalTheory.eq_zero_of_mem_closure_span_of_inner_eq_zero {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {s : Set K} {z : K} (hz : z ∈ closure (Submodule.span ℂ s : Set K))
    (h : ∀ w ∈ s, ⟪w, z⟫_ℂ = 0) : z = 0 := by sorry
