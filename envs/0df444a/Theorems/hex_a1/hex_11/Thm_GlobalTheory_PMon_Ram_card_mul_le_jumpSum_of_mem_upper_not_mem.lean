-- Prove2me | Theorems.hex_a1.hex_11.Thm_GlobalTheory_PMon_Ram_card_mul_le_jumpSum_of_mem_upper_not_mem
-- name    : GlobalTheory.PMon.Ram.card_mul_le_jumpSum_of_mem_upper_not_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:47:30.81767+00:00
-- url     : https://prove2.me/theorems/a1115a00-4f5d-5274-bc7d-460979505c1e
-- title:
--   Ram: card mul le jump Sum of mem upper not mem
-- statement:
--   The Ram construction uses the card mul le jump Sum of mem upper not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardMulLeJumpSumOfMemUpperRamificationNotMem.lean#L12-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardMulLeJumpSumOfMemUpperRamificationNotMem.lean#L12-L48

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_fa.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInitialSegmentNotInfLeFiltrationStatement
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumEqSumRangeStatement
import Definitions.hex_6c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardMulHerbrandPhiNatCastTotallyRamifiedStatement
import Definitions.hex_1f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildLowerRamificationGroupAntitoneEventuallyBotStatement
import Definitions.hex_a3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardMulLeJumpSumOfMemUpperRamificationNotMem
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

theorem GlobalTheory.PMon.Ram.card_mul_le_jumpSum_of_mem_upper_not_mem : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (B : Subgroup (L ≃ₐ[F] L)) (v : ℝ),
    lowerRamificationGroup F L 0 = ⊤ → ∀ σ ∈ upperRamificationGroup F L v, σ ∉ B →
      (Nat.card (L ≃ₐ[F] L) : ℝ) * v ≤ (jumpSum (wild F L) ⊤ B : ℝ) := by sorry
