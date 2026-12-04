-- Prove2me | Theorems.hex_87.hex_ea.Thm_GlobalTheory_Katz_LawMonoid_powerSeriesEvalTwoGroups_swapVariableGroups
-- name    : GlobalTheory.Katz.LawMonoid.powerSeriesEvalTwoGroups_swapVariableGroups
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:55:33.302519+00:00
-- url     : https://prove2.me/theorems/87ea6507-65ef-5873-a056-90517d3f7e64
-- title:
--   Law Monoid: power Series Eval Two Groups swap Variable Groups
-- statement:
--   The Law Monoid construction uses the power Series Eval Two Groups swap Variable Groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawPointsCommMonoidSubstHom.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawPointsCommMonoidSubstHom.lean#L21-L24

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_54.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalTwoGroupsRules
import Definitions.hex_a7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawPointsCommMonoidSubstHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.LawMonoid
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.Katz.LawMonoid.powerSeriesEvalTwoGroups_swapVariableGroups {τ : Type} [Finite τ] {u v : Fin d → MvPowerSeries τ R}
    (hu : ∀ i, constantCoeff (u i) = 0) (hv : ∀ i, constantCoeff (v i) = 0)
    (c : MvPowerSeries (Fin d ⊕ Fin d) R) : at2 (swap c) u v = at2 c v u := by sorry
