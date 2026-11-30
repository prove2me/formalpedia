-- Prove2me | Theorems.hex_7d.hex_c5.Thm_GlobalTheory_GoodPtsModel_good_congr
-- name    : GlobalTheory.GoodPtsModel.good_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:39:45.419029+00:00
-- url     : https://prove2.me/theorems/7dc546d8-9d59-52d6-b06b-609cbcf5d2f9
-- title:
--   Good Pts Model: good congr
-- statement:
--   The Good Pts Model construction uses the good congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/BddGoodOfBddAll.lean#L160-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/BddGoodOfBddAll.lean#L160-L164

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

theorem GlobalTheory.GoodPtsModel.good_congr {T : CDVR} {io : c.F →+* T.Fr} {y y' : IntFr Xo c T io}
    (h : (letI := io.toAlgebra; y.1.x) = (letI := io.toAlgebra; y'.1.x)) (hy : Good y) : Good y' := by sorry
