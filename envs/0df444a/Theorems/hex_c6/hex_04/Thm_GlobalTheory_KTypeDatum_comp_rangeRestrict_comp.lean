-- Prove2me | Theorems.hex_c6.hex_04.Thm_GlobalTheory_KTypeDatum_comp_rangeRestrict_comp
-- name    : GlobalTheory.KTypeDatum.comp_rangeRestrict_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:44.926635+00:00
-- url     : https://prove2.me/theorems/c6048067-da97-5035-863d-e1acf2deb79b
-- title:
--   KType Datum: comp range Restrict comp
-- statement:
--   The KType Datum construction uses the comp range Restrict comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfCompRangeRestrict.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfCompRangeRestrict.lean#L82-L90

import Mathlib
import Definitions.hex_3c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKTypeDatum
import Definitions.hex_c6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfCompRangeRestrict
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
variable {G : Type} [Group G] {K : Subgroup G} {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
  [Module ℂ V] {σ : Representation ℂ K U} {ρ : Representation ℂ G V} {e : Module.End ℂ U}

theorem GlobalTheory.KTypeDatum.comp_rangeRestrict_comp {f : LinearMap.range e →ₗ[ℂ] V} {T : Module.End ℂ U} {c : ℂ}
    (heT : e * T = c • e) : (f ∘ₗ e.rangeRestrict) ∘ₗ T = c • (f ∘ₗ e.rangeRestrict) := by sorry
