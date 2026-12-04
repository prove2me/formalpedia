-- Prove2me | Theorems.hex_64.hex_13.Thm_GlobalTheory_LocM_FJ_isFat_adm
-- name    : GlobalTheory.LocM.FJ.isFat_adm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:40.728589+00:00
-- url     : https://prove2.me/theorems/6413fb95-5247-5a04-ac70-7f03d6406309
-- title:
--   FJ: is Fat adm
-- statement:
--   The FJ construction uses the is Fat adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L249-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L249-L260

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
variable {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (N : ℕ)
variable [Module (𝓞 E) X]
variable (X)

theorem GlobalTheory.LocM.FJ.isFat_adm : IsFat (admitted H N X) := by sorry
