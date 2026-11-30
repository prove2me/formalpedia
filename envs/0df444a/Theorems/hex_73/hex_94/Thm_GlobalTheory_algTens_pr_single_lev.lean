-- Prove2me | Theorems.hex_73.hex_94.Thm_GlobalTheory_algTens_pr_single_lev
-- name    : GlobalTheory.algTens_pr_single_lev
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T07:47:44.339218+00:00
-- url     : https://prove2.me/theorems/7394bb7c-d8aa-453b-bfd0-f689835c482e
-- title:
--   Global Theory: alg Tens pr single lev
-- statement:
--   The Global Theory construction uses the alg Tens pr single lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UnitaryGlModuleProjDualTensorLevelAddTwo.lean#L13-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UnitaryGlModuleProjDualTensorLevelAddTwo.lean#L13-L43

import Mathlib
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_c4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LowKSubSingleSqrtCkvLeStatement
import Definitions.hex_ef.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CompactCasimirBoundProjectionDualTensorStatement
import Definitions.hex_89.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WtNearLeOfAddDistLe
import Definitions.hex_15.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlgTensWtNearStatement
import Definitions.hex_1a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGlModuleProjDualTensorLevelAddTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset BranchingSupport Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace
open GlobalTheory

theorem GlobalTheory.algTens_pr_single_lev :
    ∀ (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℂ M] (n : ℕ) (ε : Fin n → Bool)
      (E : Fin n → Fin n → Module.End ℂ M) (N : Fin n → Type) [∀ s, NormedAddCommGroup (N s)]
      [∀ s, InnerProductSpace ℂ (N s)] (F : ∀ s, Fin n → Fin n → Module.End ℂ (N s))
      (io : ∀ s, N s →ₗ[ℂ] (Fin n → M)) (pr : ∀ s, (Fin n → M) →ₗ[ℂ] N s) (μ : Fin n → ℝ) (kk j : ℕ) (bv : ℝ)
      (w : M), IsMod ε E μ → (∀ s, IsMod ε (F s) (μ - Pi.single s 1)) → AlgTens ε E N F io pr →
      Shape ε kk μ bv → j ≤ 4 * n ^ 2 → Lev ε E μ j w →
      ∀ c s, Lev ε (F s) (μ - Pi.single s 1) (j + 2) (pr s (Pi.single c w)) := by sorry
