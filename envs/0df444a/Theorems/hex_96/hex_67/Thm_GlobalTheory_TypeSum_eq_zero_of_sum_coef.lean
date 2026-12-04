-- Prove2me | Theorems.hex_96.hex_67.Thm_GlobalTheory_TypeSum_eq_zero_of_sum_coef
-- name    : GlobalTheory.TypeSum.eq_zero_of_sum_coef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:58:03.194064+00:00
-- url     : https://prove2.me/theorems/96674526-71f3-5aed-b980-c320e9296f93
-- title:
--   Type Sum: eq zero of sum coef
-- statement:
--   The Type Sum construction uses the eq zero of sum coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRankOneIsAvg.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRankOneIsAvg.lean#L12-L26

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_a5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAvgClosure
import Definitions.hex_81.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerKAvgNeZero
import Definitions.hex_e0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactAverageKFiniteFiniteRankStatement
import Definitions.hex_9d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRankOneIsAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum

theorem GlobalTheory.TypeSum.eq_zero_of_sum_coef {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Mx n → (H →L[ℂ] H)} {d : ℝ} (hd : IsFdeg (muG ε) σ d) {m : ℕ} {a y : Fin m → H} (ha : Orthonormal ℂ a)
    (h0 : ∀ g ∈ UJset ε, ∑ j, ⟪y j, σ g (a j)⟫_ℂ = 0) (k : Fin m) : y k = 0 := by sorry
