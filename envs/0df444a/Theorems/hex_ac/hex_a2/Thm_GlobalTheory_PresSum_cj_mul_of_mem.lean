-- Prove2me | Theorems.hex_ac.hex_a2.Thm_GlobalTheory_PresSum_cj_mul_of_mem
-- name    : GlobalTheory.PresSum.cj_mul_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:37:13.995954+00:00
-- url     : https://prove2.me/theorems/aca27c59-3516-5234-912f-7d187b2e58de
-- title:
--   Pres Sum: cj mul of mem
-- statement:
--   The Pres Sum construction uses the cj mul of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PresentationClosedUnderBoundedCombination.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PresentationClosedUnderBoundedCombination.lean#L9-L13

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_e1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationClosedUnderBoundedCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory GlobalTheory.PresSum

theorem GlobalTheory.PresSum.cj_mul_of_mem (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) {a b : ℂ} (ha : a ∈ M) (hb : b ∈ M) :
    StandardLatticesGL3.cj M ρ (a * b) = StandardLatticesGL3.cj M ρ a * StandardLatticesGL3.cj M ρ b := by sorry
