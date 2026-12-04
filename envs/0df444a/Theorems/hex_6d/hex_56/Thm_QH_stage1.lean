-- Prove2me | Theorems.hex_6d.hex_56.Thm_QH_stage1
-- name    : QH.stage1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:30:59.357636+00:00
-- url     : https://prove2.me/theorems/6d56a8a6-8661-5d29-8ea6-758801fea955
-- title:
--   QH: stage1
-- statement:
--   The QH construction uses the stage1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/Stage1Succ.lean#L36-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/Stage1Succ.lean#L36-L95

import Definitions.hex_ed.hex_e9.Def_Development_AutomorphicArithmetic_MeanSquareBounds_PrimeSetTwoBounds
import Definitions.hex_2a.hex_42.Def_Development_AutomorphicArithmetic_MeanSquareBounds_StagePow
import Definitions.hex_46.hex_a6.Def_Development_AutomorphicArithmetic_MeanSquareBounds_Stage1Succ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.HermitianLattices.ZeroFreeRegionGL2 Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open QH

theorem QH.stage1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε τ K η : ℝ) (N₀ : ℕ), 0 < ε → ε < 1 / 52 → 0 < τ → 1 ≤ K → 0 < η → 0 < N₀ → ∃ Y₀ : ℝ, ∀ Y ≥ Y₀,
      (primePairSetFirst (Y ^ (ε / 5))).Nonempty ∧ ∀ B ⊆ primePairSetFirst (Y ^ (ε / 5)),
        (∀ q ∈ B, ¬ GoodQ N₀ C τ Y (Y ^ K) (Y ^ (ε / 5)) q) → (B.card : ℝ) ≤ η * (primePairSetFirst (Y ^ (ε / 5))).card := by sorry
