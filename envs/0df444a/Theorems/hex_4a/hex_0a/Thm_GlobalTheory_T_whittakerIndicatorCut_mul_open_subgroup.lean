-- Prove2me | Theorems.hex_4a.hex_0a.Thm_GlobalTheory_T_whittakerIndicatorCut_mul_open_subgroup
-- name    : GlobalTheory.T.whittakerIndicatorCut_mul_open_subgroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:51:10.490585+00:00
-- url     : https://prove2.me/theorems/4a0aab3d-435f-570c-b3ba-8048374b197f
-- title:
--   T: whittaker Indicator Cut mul open subgroup
-- statement:
--   The T construction uses the whittaker Indicator Cut mul open subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerIndicatorCutMulOpenSubgroupStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerIndicatorCutMulOpenSubgroupStatement.lean#L7-L8

import Mathlib
import Definitions.hex_16.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerIndicatorCutMulOpenSubgroup
import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_eb.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerIndicatorCutMulOpenSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.whittakerIndicatorCut_mul_open_subgroup : ∀ {F : Type} [NormedField F] (ψ : AddChar F ℂ) {n : ℕ} (U : Subgroup (GL (Fin n) F)), IsOpen (U : Set (GL (Fin n) F)) → ∀ X A : Set (GL (Fin n) F), (∀ x ∈ X, ∀ u ∈ U, x * u ∈ X) → GlobalTheory.JSW.Cut.Cuts ψ (U : Set (GL (Fin n) F)) X A → ∃ U₁ : Subgroup (GL (Fin n) F), U₁ ≤ U ∧ IsOpen (U₁ : Set (GL (Fin n) F)) ∧ GlobalTheory.JSW.Cut.Cuts ψ (U : Set (GL (Fin n) F)) X {g | ∃ a ∈ A, ∃ u ∈ U₁, g = a * u} := by sorry
