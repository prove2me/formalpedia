-- Prove2me | Theorems.hex_bd.hex_5c.Thm_GlobalTheory_KTypeDatum_isKTypeDatum_range
-- name    : GlobalTheory.KTypeDatum.isKTypeDatum_range
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:06:14.517886+00:00
-- url     : https://prove2.me/theorems/bd5c701d-db3a-44b2-aa8a-581fe974f170
-- title:
--   KType Datum: is KType Datum range
-- statement:
--   The KType Datum construction uses the is KType Datum range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfCompRangeRestrict.lean#L100-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfCompRangeRestrict.lean#L100-L114

import Mathlib
import Definitions.hex_3c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKTypeDatum
import Definitions.hex_c6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfCompRangeRestrict
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.KTypeTest GlobalTheory.KTypeDatum
open GlobalTheory GlobalTheory.KTypeDatum
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.KTypeDatum.isKTypeDatum_range {π₀ : IrrGL k} {t N : ℕ} {J : Subgroup (KO k (Fin N))} {W : Type} [AddCommGroup W]
    [Module ℂ W] {τ : Representation ℂ J W} {q : ℕ} {T : ℕ → Module.End ℂ (indSpace J τ)}
    (h : IsHeckeTypeDatum π₀ t J τ q T) (e : Module.End ℂ (indSpace J τ)) (he : e * e = e)
    (heT : ∀ i, i + 1 < t → e * T i = (q : ℂ) • e)
    (hc : ∀ κ : KO k (Fin N), ind J τ κ * e = e * ind J τ κ)
    (hfix : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (F : indSpace J τ →ₗ[ℂ] V),
      (∀ i, i + 1 < t → F ∘ₗ T i = (q : ℂ) • F) → F ∘ₗ e = F) :
    IsKTypeDatum π₀ t J τ (LinearMap.range e) (range_stable hc) := by sorry
