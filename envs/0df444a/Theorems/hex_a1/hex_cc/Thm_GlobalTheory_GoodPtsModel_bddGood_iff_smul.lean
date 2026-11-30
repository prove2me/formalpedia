-- Prove2me | Theorems.hex_a1.hex_cc.Thm_GlobalTheory_GoodPtsModel_bddGood_iff_smul
-- name    : GlobalTheory.GoodPtsModel.bddGood_iff_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:33.368852+00:00
-- url     : https://prove2.me/theorems/a1cc12b5-852d-5a6d-9f5f-11e80cfcf3b3
-- title:
--   Good Pts Model: bdd Good iff smul
-- statement:
--   The Good Pts Model construction uses the bdd Good iff smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/BddGoodOfBddAll.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/BddGoodOfBddAll.lean#L46-L48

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

theorem GlobalTheory.GoodPtsModel.bddGood_iff_smul (κ : c.F) (f : Rul Xo c) : BddGood Xo c la κ f ↔ BddGood Xo c la 1 (κ • f) := by sorry
