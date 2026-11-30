-- Prove2me | Theorems.hex_a5.hex_ec.Thm_GlobalTheory_HomFixUniv_MapIff_gs_eval_cst
-- name    : GlobalTheory.HomFixUniv.MapIff.gs_eval_cst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:03:11.471355+00:00
-- url     : https://prove2.me/theorems/a5ec5f16-2591-5e66-a7c1-e9318dff2ab6
-- title:
--   Map Iff: gs eval cst
-- statement:
--   The Map Iff construction uses the gs eval cst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingFormsIffProportionalPullbacks.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingFormsIffProportionalPullbacks.lean#L49-L54

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_79.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingFormsIffProportionalPullbacks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixUniv GlobalTheory.HomFixUniv.MapIff
variable {X Z : Scheme.{0}}

theorem GlobalTheory.HomFixUniv.MapIff.gs_eval_cst {R σ : Type} [CommRing R] (f : X ⟶ Sp R) (r : Z ⟶ X) (z : Z) (U : X.Opens) (h : r z ∈ U)
    (x : σ → Γ(X, U)) (F : MvPolynomial σ R) :
    gs r z U (MvPolynomial.eval₂Hom (GlobalTheory.AbLaw.cst f U) x F) =
      MvPolynomial.eval₂Hom (gc (r ≫ f) z) (fun j => gs r z U (x j)) F := by sorry
