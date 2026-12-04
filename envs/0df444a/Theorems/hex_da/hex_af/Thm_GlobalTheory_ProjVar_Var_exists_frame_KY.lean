-- Prove2me | Theorems.hex_da.hex_af.Thm_GlobalTheory_ProjVar_Var_exists_frame_KY
-- name    : GlobalTheory.ProjVar.Var.exists_frame_KY
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:37:52.020642+00:00
-- url     : https://prove2.me/theorems/daafc660-8924-51c2-821c-4ef39c68d0c0
-- title:
--   Var: exists frame KY
-- statement:
--   The Var construction uses the exists frame KY property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L215-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L215-L222

import Mathlib
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem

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

theorem GlobalTheory.ProjVar.Var.exists_frame_KY (x : Y.X) : ∃ (U : Y.X.Opens) (hx : x ∈ U)
    (ω : TopForm.FormsOn Y.str Y.dim U) (g : Y.Fnˣ), TopForm.IsFrame ω ∧
      Y.omega0 = (g : Y.Fn) • formOf U (gen_mem hx) ω ∧ ∀ y ∈ U, Y.KY.IsEqn y g := by sorry
