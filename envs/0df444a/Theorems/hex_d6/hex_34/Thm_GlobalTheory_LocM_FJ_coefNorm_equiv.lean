-- Prove2me | Theorems.hex_d6.hex_34.Thm_GlobalTheory_LocM_FJ_coefNorm_equiv
-- name    : GlobalTheory.LocM.FJ.coefNorm_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:12.929666+00:00
-- url     : https://prove2.me/theorems/d6349730-845e-5426-8cff-2fea76a151c9
-- title:
--   FJ: coef Norm equiv
-- statement:
--   The FJ construction uses the coef Norm equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L148-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L148-L164

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {L L' : Type} [AddCommGroup L] [AddCommGroup L'] {K : Type} [NormedField K]
variable {P : Set L} {Val : L → LaurentSeries K → Prop} {χ : Module.Dual ℤ L}

theorem GlobalTheory.LocM.FJ.coefNorm_equiv (ε : L ≃ₗ[ℤ] L') {P' : Set L'} {Val' : L' → LaurentSeries K → Prop} (hP : ∀ γ, ε γ ∈ P' ↔ γ ∈ P)
    (hV : ∀ γ r, Val' (ε γ) r ↔ Val γ r) (χ' : Module.Dual ℤ L') :
    coefNorm P Val (ε.dualMap χ') = coefNorm P' Val' χ' := by sorry
