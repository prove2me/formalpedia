-- Prove2me | Theorems.hex_82.hex_c6.Thm_GlobalTheory_PMon_Ram_finiteTowerBound
-- name    : GlobalTheory.PMon.Ram.finiteTowerBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:05:33.062215+00:00
-- url     : https://prove2.me/theorems/82c65d19-7da5-55b0-b6a5-bbb7249a36d1
-- title:
--   Ram: finite Tower Bound
-- statement:
--   The Ram construction uses the finite Tower Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCongruenceFiltrationFiniteTowerBound.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCongruenceFiltrationFiniteTowerBound.lean#L15-L37

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_d4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoublingArithStep
import Definitions.hex_d2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildJumpSumLeOfDetectingCoboundaryCharactersStatement
import Definitions.hex_c2.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CommutatorMemOfCoboundaryDetectsQuotientStatement
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeWildJumpSumOfElementaryAbelianStatement
import Definitions.hex_58.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumLeAddStatement
import Definitions.hex_30.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumPowGrowthStatement
import Definitions.hex_1f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildLowerRamificationGroupAntitoneEventuallyBotStatement
import Definitions.hex_0f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCongruenceFiltrationFiniteTowerBound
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

theorem GlobalTheory.PMon.Ram.finiteTowerBound : ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (p E T : ℕ) (G : ℕ → Subgroup (L ≃ₐ[K] L)), p.Prime → 0 < E → OrdIs L p E → AxIn K L p → Antitone G → G 0 ≤ lowerRamificationGroup K L 0 → ¬ G 0 ≤ G 1 → (∀ σ ∈ G 0, σ ^ p ∈ G 1) → (∀ j, j + 1 ≤ 2 * T + 8 → ∀ σ ∈ G 0, σ ^ p ∈ G (j + 1) → σ ∈ G j) → (∀ k ≤ 2 * T, Detects p 8 (G k) (G (k + 8))) → 2 ^ T * Nat.card ↥(G 0) < E := by sorry
