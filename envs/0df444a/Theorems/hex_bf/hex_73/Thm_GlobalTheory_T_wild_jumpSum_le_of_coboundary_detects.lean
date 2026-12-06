-- Prove2me | Theorems.hex_bf.hex_73.Thm_GlobalTheory_T_wild_jumpSum_le_of_coboundary_detects
-- name    : GlobalTheory.T.wild_jumpSum_le_of_coboundary_detects
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:38:53.586801+00:00
-- url     : https://prove2.me/theorems/bf73832d-ac57-50ef-a79c-e2162e61fe28
-- title:
--   T: wild jump Sum le of coboundary detects
-- statement:
--   The T construction uses the wild jump Sum le of coboundary detects property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WildJumpSumLeOfCoboundaryDetectsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WildJumpSumLeOfCoboundaryDetectsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildJumpSumLeOfCoboundaryDetects
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_36.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildJumpSumLeOfCoboundaryDetectsStatement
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

theorem GlobalTheory.T.wild_jumpSum_le_of_coboundary_detects : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p E r : ℕ) (B : Subgroup (L ≃ₐ[F] L)), p.Prime → 0 < E → OrdIs L p E → AxIn F L p → Detects p r ⊤ B → jumpSum (wild F L) ⊤ B ≤ 6 * E := by sorry
