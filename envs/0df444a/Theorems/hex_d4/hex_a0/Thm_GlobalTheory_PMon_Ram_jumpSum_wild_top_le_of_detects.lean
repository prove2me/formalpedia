-- Prove2me | Theorems.hex_d4.hex_a0.Thm_GlobalTheory_PMon_Ram_jumpSum_wild_top_le_of_detects
-- name    : GlobalTheory.PMon.Ram.jumpSum_wild_top_le_of_detects
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:20.097484+00:00
-- url     : https://prove2.me/theorems/d4a040e6-ad84-5617-8099-0f546898435f
-- title:
--   Ram: jump Sum wild top le of detects
-- statement:
--   The Ram construction uses the jump Sum wild top le of detects property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WildJumpSumLeOfCoboundaryDetects.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WildJumpSumLeOfCoboundaryDetects.lean#L13-L33

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_a3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpSumKernelCoboundaryCharLeSixMulStatement
import Definitions.hex_fa.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInitialSegmentNotInfLeFiltrationStatement
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumEqSumRangeStatement
import Definitions.hex_38.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumMonoOfLeStatement
import Definitions.hex_1f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildLowerRamificationGroupAntitoneEventuallyBotStatement
import Definitions.hex_1c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildJumpSumLeOfCoboundaryDetects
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

theorem GlobalTheory.PMon.Ram.jumpSum_wild_top_le_of_detects : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p E r : ℕ) (B : Subgroup (L ≃ₐ[F] L)), p.Prime → 0 < E → OrdIs L p E → AxIn F L p → Detects p r ⊤ B → jumpSum (wild F L) ⊤ B ≤ 6 * E := by sorry
