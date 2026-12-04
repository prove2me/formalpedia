-- Prove2me | Theorems.hex_b4.hex_7b.Thm_GlobalTheory_LocM_FJ_IsExpansion_coeff_eq
-- name    : GlobalTheory.LocM.FJ.IsExpansion.coeff_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:55:50.605344+00:00
-- url     : https://prove2.me/theorems/b47b421e-f913-5b59-9d73-c5331bd20f01
-- title:
--   Is Expansion: coeff eq
-- statement:
--   The Is Expansion construction uses the coeff eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L104-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L104-L111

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

theorem GlobalTheory.LocM.FJ.IsExpansion.coeff_eq {c : Module.Dual ℤ L → K} (h : IsExpansion P Val c) {γ : L} (hγ : Isolates P γ χ)
    {r : LaurentSeries K} (hr : Val γ r) : r.coeff (χ γ) = c χ := by sorry
