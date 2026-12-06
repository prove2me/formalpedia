-- Prove2me | Theorems.hex_64.hex_5a.Thm_GlobalTheory_ThetaTraceTest_isThetaTrace_mulT_iff
-- name    : GlobalTheory.ThetaTraceTest.isThetaTrace_mulT_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:46:06.054229+00:00
-- url     : https://prove2.me/theorems/645a4d79-28c5-576f-968a-c5b3d3e2d08b
-- title:
--   Theta Trace Test: is Theta Trace mul T iff
-- statement:
--   The Theta Trace Test construction uses the is Theta Trace mul T iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsThetaTraceMulTIff.lean#L42-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsThetaTraceMulTIff.lean#L42-L62

import Mathlib
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EmbeddingSectionsSpanGeometricFibre
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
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
open GlobalTheory GlobalTheory.ThetaTraceTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ThetaTraceTest.isThetaTrace_mulT_iff {p : ℕ} (hp : 1 ≤ p) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ Xo.X)
    (s u : LB.Sec (PPx x)) :
    IsThetaTrace Xo.univ.t.G Xo.univ.t.PP (x := x) (x' := x) (mulT Xo.univ.t.G (Over.mk x) p).left p s u ↔ u = s := by sorry
