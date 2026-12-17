-- Prove2me | Theorems.hex_d8.hex_45.Thm_GlobalTheory_SiegelTor_not_isMonomial_of_odd
-- name    : GlobalTheory.SiegelTor.not_isMonomial_of_odd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:40:04.770821+00:00
-- url     : https://prove2.me/theorems/d845ba08-2768-56b4-bd64-4580ee03e073
-- title:
--   Siegel Tor: not is Monomial of odd
-- statement:
--   The Siegel Tor construction uses the not is Monomial of odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/EqZeroIffSubsingleton.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/EqZeroIffSubsingleton.lean#L67-L73

import Mathlib
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_a6.hex_ee.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__EqZeroIffSubsingleton_b2bcc44c826ba9bb
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM
open GlobalTheory GlobalTheory.SiegelTor
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {m : ℕ}
omit [IsLocalRing R]

theorem GlobalTheory.SiegelTor.not_isMonomial_of_odd (D : DegPre R) (t : Fin 1 → R) (γ : LinearMap.BilinForm ℤ D.X) {y : D.X} (hy : γ y y = 1)
    {n : ℕ} (hn : Odd n) : ¬ IsMonomial D t fun _ => (n : ℤ) • γ := by sorry
