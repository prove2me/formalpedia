-- Prove2me | Theorems.hex_cd.hex_57.Thm_GlobalTheory_ProjVar_riemannRoch_hyperplane_ne_bot
-- name    : GlobalTheory.ProjVar.riemannRoch_hyperplane_ne_bot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:37:35.743863+00:00
-- url     : https://prove2.me/theorems/cd575a22-3e5a-58d4-830e-b6a1e72f19ef
-- title:
--   Proj Var: riemann Roch hyperplane ne bot
-- statement:
--   The Proj Var construction uses the riemann Roch hyperplane ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L529-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L529-L532

import Mathlib
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open ProjSpace
variable (F : Type) [Field F] (n : ℕ)

theorem GlobalTheory.ProjVar.riemannRoch_hyperplane_ne_bot : (proj F n).H0 (projHyp F n) ≠ ⊥ := by sorry
