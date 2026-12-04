-- Prove2me | Theorems.hex_95.hex_6d.Thm_GlobalTheory_PMon_Ram_restrictNormalHom_mem_lowerRamificationGroup_zero
-- name    : GlobalTheory.PMon.Ram.restrictNormalHom_mem_lowerRamificationGroup_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:24:47.460597+00:00
-- url     : https://prove2.me/theorems/956d6880-650b-56ef-acbc-95d9b36c5092
-- title:
--   Ram: restrict Normal Hom mem lower Ramification Group zero
-- statement:
--   The Ram construction uses the restrict Normal Hom mem lower Ramification Group zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictNormalHomMemLowerRamificationGroupZero.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictNormalHomMemLowerRamificationGroupZero.lean#L9-L27

import Mathlib
import Definitions.hex_8c.hex_41.Def_GroundTheory_LocalFields_Examples
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldIntegerIffAlgebraicClosureNormStatement
import Definitions.hex_ee.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictNormalHomMemLowerRamificationGroupZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.restrictNormalHom_mem_lowerRamificationGroup_zero : ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[l] L] [ValuativeExtension ℚ_[l] L] [FiniteDimensional ℚ_[l] L] [IsGalois ℚ_[l] L] [Algebra L (Om l)] [IsScalarTower ℚ_[l] L (Om l)] (σ : GQ l), (∀ x : Om l, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) → AlgEquiv.restrictNormalHom L σ ∈ lowerRamificationGroup ℚ_[l] L 0 := by sorry
