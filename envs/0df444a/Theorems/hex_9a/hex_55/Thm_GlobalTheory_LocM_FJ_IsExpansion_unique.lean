-- Prove2me | Theorems.hex_9a.hex_55.Thm_GlobalTheory_LocM_FJ_IsExpansion_unique
-- name    : GlobalTheory.LocM.FJ.IsExpansion.unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:02:53.41931+00:00
-- url     : https://prove2.me/theorems/9a5555c2-f33e-5231-8b40-f611e679d26d
-- title:
--   Is Expansion: unique
-- statement:
--   The Is Expansion construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L132-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L132-L139

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique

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

theorem GlobalTheory.LocM.FJ.IsExpansion.unique [Module.Finite ℤ L] {c c' : Module.Dual ℤ L → K} (hc : IsExpansion P Val c)
    (hc' : IsExpansion P Val c') (h : IsFat P) (hne : P.Nonempty) (hV : ∀ γ ∈ P, ∃ r, Val γ r) : c = c' := by sorry
