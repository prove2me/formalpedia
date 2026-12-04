-- Prove2me | Theorems.hex_aa.hex_41.Thm_GlobalTheory_LocM_FJ_coefSet_le
-- name    : GlobalTheory.LocM.FJ.coefSet_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:17.927106+00:00
-- url     : https://prove2.me/theorems/aa41571f-e6fb-5b9a-ac47-cef18c731127
-- title:
--   FJ: coef Set le
-- statement:
--   The FJ construction uses the coef Set le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L141-L143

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

theorem GlobalTheory.LocM.FJ.coefSet_le {B : ℝ} (h : ∀ γ ∈ P, ∀ r, Val γ r → ∀ n, ‖r.coeff n‖ ≤ B) : ∀ x ∈ coefSet P Val χ, x ≤ B := by sorry
