-- Prove2me | Theorems.hex_af.hex_31.Thm_GlobalTheory_GoodPtsModel_bddGood_one_iff
-- name    : GlobalTheory.GoodPtsModel.bddGood_one_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:39:45.34852+00:00
-- url     : https://prove2.me/theorems/af31194f-fd57-5552-9882-1cac75e36151
-- title:
--   Good Pts Model: bdd Good one iff
-- statement:
--   The Good Pts Model construction uses the bdd Good one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/BddGoodOfBddAll.lean#L178-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/BddGoodOfBddAll.lean#L178-L188

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGoodOfBddAll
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
open GlobalTheory GlobalTheory.GoodPtsModel
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable {la : HeightOneSpectrum (𝓞 c.F)}

theorem GlobalTheory.GoodPtsModel.bddGood_one_iff (hne : IntFrNe Xo c (fun _ _ y => y.IsAlg ∧ Good y)) {κ : c.F} (hκ : κ ≠ 0) :
    BddGood Xo c la κ 1 ↔ 0 ≤ vLa la κ := by sorry
