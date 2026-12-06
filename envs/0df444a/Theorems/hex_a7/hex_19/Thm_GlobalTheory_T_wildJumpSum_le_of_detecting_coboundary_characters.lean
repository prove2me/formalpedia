-- Prove2me | Theorems.hex_a7.hex_19.Thm_GlobalTheory_T_wildJumpSum_le_of_detecting_coboundary_characters
-- name    : GlobalTheory.T.wildJumpSum_le_of_detecting_coboundary_characters
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:38:55.197989+00:00
-- url     : https://prove2.me/theorems/a71944f1-5e78-5609-adef-e88922697b9e
-- title:
--   T: wild Jump Sum le of detecting coboundary characters
-- statement:
--   The T construction uses the wild Jump Sum le of detecting coboundary characters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WildJumpSumLeOfDetectingCoboundaryCharactersStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WildJumpSumLeOfDetectingCoboundaryCharactersStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildJumpSumLeOfDetectingCoboundaryCharacters
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_d2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildJumpSumLeOfDetectingCoboundaryCharactersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.wildJumpSum_le_of_detecting_coboundary_characters : ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (p E r : ℕ) (A B : Subgroup (L ≃ₐ[K] L)), p.Prime → 0 < E → OrdIs L p E → AxIn K L p → Detects p r A B → jumpSum (wild K L) A B ≤ 6 * E := by sorry
