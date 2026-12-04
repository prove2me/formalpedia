-- Prove2me | Theorems.hex_54.hex_79.Thm_P2M_GlobalTheory_ProjVar_Var_range___0e169fcd68d2
-- name    : P2M_GlobalTheory_ProjVar_Var_range___0e169fcd68d2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:38:20.160484+00:00
-- url     : https://prove2.me/theorems/5479ceee-045f-51c9-adfd-71dbee0afa7d
-- title:
--   P2 M Global Theory Proj Var Var range   0e169fcd68d2: P2 M Global Theory Proj Var Var range   0e169fcd68d2
-- statement:
--   The P2 M Global Theory Proj Var Var range   0e169fcd68d2 construction uses the P2 M Global Theory Proj Var Var range   0e169fcd68d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L91-L99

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
attribute [local instance] MvPolynomial.gradedAlgebra

theorem P2M_GlobalTheory_ProjVar_Var_range___0e169fcd68d2 : Set.range Y.ι =
    ProjectiveSpectrum.zeroLocus (ProjSpace.grading F Y.N) Y.coneIdeal := by sorry

alias «GlobalTheory».«ProjVar».«Var».«range_ι» := P2M_GlobalTheory_ProjVar_Var_range___0e169fcd68d2
