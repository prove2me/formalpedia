-- Prove2me | Theorems.hex_6c.hex_5b.Thm_GlobalTheory_TypeSum_Closed_rank_one_mem
-- name    : GlobalTheory.TypeSum.Closed.rank_one_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:05:36.186213+00:00
-- url     : https://prove2.me/theorems/6c5b53b9-24cf-5f75-9c32-7e91fb9f32bf
-- title:
--   Closed: rank one mem
-- statement:
--   The Closed construction uses the rank one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RankOneOperatorMemOfTranslationAverageClosed.lean#L75-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RankOneOperatorMemOfTranslationAverageClosed.lean#L75-L114

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_a5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAvgClosure
import Definitions.hex_81.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerKAvgNeZero
import Definitions.hex_e7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactAverageKFiniteFiniteRank
import Definitions.hex_9d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRankOneIsAvg
import Definitions.hex_44.hex_66.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RankOneOperatorMemOfTranslationAverageClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.Closed
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem GlobalTheory.TypeSum.Closed.rank_one_mem (h : Std ε σ) (P : (H → H) → Prop) (A1 : ∀ g ∈ UJset ε, P (σ g))
    (A2 : ∀ T T' : H → H, P T → P T' → P (fun w => T w + T' w) ∧ P (fun w => T (T' w)))
    (A3 : ∀ (c : ℂ) (T : H → H), P T → P (fun w => c • T w)) (A5 : P (fun _ => 0))
    {e : KG ε → ℂ} (hQavg : P (kAvg ε σ e)) {m : ℕ} {a c : Fin m → H} (ha : Orthonormal ℂ a)
    (hQ : ∀ w, kAvg ε σ e w = ∑ j, ⟪c j, w⟫_ℂ • a j) (k : Fin m) :
    P (fun w => ⟪c k, w⟫_ℂ • ∑ i, ⟪c i, c k⟫_ℂ • a i) := by sorry
