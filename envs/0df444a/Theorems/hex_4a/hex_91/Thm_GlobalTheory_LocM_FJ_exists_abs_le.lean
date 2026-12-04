-- Prove2me | Theorems.hex_4a.hex_91.Thm_GlobalTheory_LocM_FJ_exists_abs_le
-- name    : GlobalTheory.LocM.FJ.exists_abs_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:23.28164+00:00
-- url     : https://prove2.me/theorems/4a91a6f9-b7b6-5f4d-83a4-960fad7ee7d9
-- title:
--   FJ: exists abs le
-- statement:
--   The FJ construction uses the exists abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L222-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonnegAdmissibleIffPositiveDefinite.lean#L222-L238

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

theorem GlobalTheory.LocM.FJ.exists_abs_le {β : LinearMap.BilinForm ℤ X} (hs : ∀ y z, β y z = β z y) (hp : ∀ y, y ≠ 0 → 0 < β y y)
    (δ : LinearMap.BilinForm ℤ X) : ∃ C : ℕ, ∀ y, |δ y y| ≤ C * β y y := by sorry
