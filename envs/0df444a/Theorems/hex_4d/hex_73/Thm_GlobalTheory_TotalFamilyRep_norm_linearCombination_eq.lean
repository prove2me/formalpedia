-- Prove2me | Theorems.hex_4d.hex_73.Thm_GlobalTheory_TotalFamilyRep_norm_linearCombination_eq
-- name    : GlobalTheory.TotalFamilyRep.norm_linearCombination_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:16:00.973477+00:00
-- url     : https://prove2.me/theorems/4d73597e-a679-5f21-a7b0-b3b2da7b1227
-- title:
--   Total Family Rep: norm linear Combination eq
-- statement:
--   The Total Family Rep construction uses the norm linear Combination eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryRepOfActionOnTotalFamily.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryRepOfActionOnTotalFamily.lean#L10-L16

import Mathlib
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Definitions.hex_3d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRepOfActionOnTotalFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TotalFamilyRep
variable {S H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.TotalFamilyRep.norm_linearCombination_eq (E F : S → H) (h : ∀ p q, inner ℂ (F p) (F q) = inner ℂ (E p) (E q))
    (x : S →₀ ℂ) : ‖Finsupp.linearCombination ℂ F x‖ = ‖Finsupp.linearCombination ℂ E x‖ := by sorry
