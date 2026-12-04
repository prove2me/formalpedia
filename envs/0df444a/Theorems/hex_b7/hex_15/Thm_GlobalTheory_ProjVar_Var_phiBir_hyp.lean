-- Prove2me | Theorems.hex_b7.hex_15.Thm_GlobalTheory_ProjVar_Var_phiBir_hyp
-- name    : GlobalTheory.ProjVar.Var.phiBir_hyp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:37:36.317635+00:00
-- url     : https://prove2.me/theorems/b715bb3d-7298-5d24-ae78-5f76623b61fb
-- title:
--   Var: phi Bir hyp
-- statement:
--   The Var construction uses the phi Bir hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L443-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L443-L464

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
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
open ProjSpace
variable {i : Fin (Y.N + 1)} (hi : Y.ι (genericPoint Y.X) ∈ chart F Y.N i)

theorem GlobalTheory.ProjVar.Var.phiBir_hyp : Y.phiBir (Y.hyp hi) (Set.range (Y.coordFn hi)) := by sorry
