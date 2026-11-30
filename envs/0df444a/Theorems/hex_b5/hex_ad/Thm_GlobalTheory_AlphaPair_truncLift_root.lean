-- Prove2me | Theorems.hex_b5.hex_ad.Thm_GlobalTheory_AlphaPair_truncLift_root
-- name    : GlobalTheory.AlphaPair.truncLift_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:29:41.871392+00:00
-- url     : https://prove2.me/theorems/b5ad8ea1-f3d4-47f6-ba02-f7353a352cff
-- title:
--   Alpha Pair: trunc Lift root
-- statement:
--   The Alpha Pair construction uses the trunc Lift root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/EqOneOfTangentVectorEqOne.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/EqOneOfTangentVectorEqOne.lean#L36-L38

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_1f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EqOneOfTangentVectorEqOne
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair
open Polynomial
variable {Ω : Type} [Field Ω] {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.AlphaPair.truncLift_root {A : Type} [CommRing A] [Algebra Ω A] (a : A) (ha : a ^ p = 0) :
    truncLift (Ω := Ω) a ha (AdjoinRoot.root _) = a := by sorry
