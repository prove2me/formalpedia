-- Prove2me | Theorems.hex_94.hex_bc.Thm_Formalism_MainNotions_flipOneThree_Pf_cloud_count
-- name    : Formalism.MainNotions.flipOneThree.Pf.cloud_count
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:58:41.497333+00:00
-- url     : https://prove2.me/theorems/94bc5553-eb76-50b5-8ba9-4aa0c6070508
-- title:
--   Pf: cloud count
-- statement:
--   The Pf construction uses the cloud count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudCount.lean#L30-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudCount.lean#L30-L186

import Definitions.hex_f0.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfFintype
import Definitions.hex_9b.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudCount
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
variable {p n' : ℕ} (R : RS p n') {m : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.cloud_count (hS : LemmaSMat) (hRet : LatRetract) (hBP : BePerfect) (hD3 : DualHeightBasis)
    (H Hp lam : Fin n' → Fin (m + 1) → ℤ) (hdH : IsDominant H) (hdHp : IsDominant Hp)
    (e : Edge R.W R.Qq (m + 1)) (he : IsEdge p n' 1 e) (t c₂ c₃ : ℕ) (hc : c₃ ≤ c₂) (D₁ : ℝ) (hD : 0 ≤ D₁)
    (hDc : 4 * D₁ < c₂) (nb kk : ℕ) (io : Vsp R.Kf H →ₗ[R.Kf] Vsp R.Kf Hp)
    (U : Fin nb → Vsp R.Kf H →ₗ[R.Kf] Vsp R.Kf lam) (L : Fin nb → Vsp R.Kf lam →ₗ[R.Kf] Vsp R.Kf Hp)
    (ka : Fin nb → ℕ) (hka : ∀ b, ka b ≤ kk)
    (h24 : ∀ a b F, L a (U b F) = if a = b then ((p : R.Kf) ^ ka b) • io F else 0)
    (hiso : ∀ F, io F ∈ Re p R.ι R.σ R.w 1 Hp e ↔ F ∈ Re p R.ι R.σ R.w 1 H e)
    (hio : ∀ F ∈ CCL R H t c₂ e, io F ∈ CCL R Hp t c₂ e)
    (hU : ∀ b, ∀ F ∈ CCL R H t c₂ e, U b F ∈ CCL R lam t c₂ e)
    (hL : ∀ a, ∀ g ∈ CCL' R Hp t c₂ e, ((p : R.Kf) ^ (Ar 1 Hp - Ar 1 lam)) • (g ∘ₗ L a) ∈ CCL' R lam t c₃ e)
    (n1 n2 : ℕ) (f1 : FacL R H t c₂ e n1 D₁) (f2 : FacL R Hp t c₂ e n2 D₁) :
    ∃ r : ℕ, (n1 : ℝ) + n2 - dL R Hp ≤ r ∧ FacL R lam t c₃ e (nb * r) (2 * D₁ + kk) := by sorry
