-- Prove2me | Theorems.hex_c2.hex_16.Thm_GlobalTheory_ThetaTraceTest_hkTr_scale_iff
-- name    : GlobalTheory.ThetaTraceTest.hkTr_scale_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:20:23.824407+00:00
-- url     : https://prove2.me/theorems/c21671ad-65aa-5a21-b1ee-e3c9935a0d4c
-- title:
--   Theta Trace Test: hk Tr scale iff
-- statement:
--   The Theta Trace Test construction uses the hk Tr scale iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsThetaTraceMulTIff.lean#L68-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsThetaTraceMulTIff.lean#L68-L84

import Mathlib
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EmbeddingSectionsSpanGeometricFibre
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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

theorem GlobalTheory.ThetaTraceTest.hkTr_scale_iff {p : ℕ} (hp : 1 ≤ p) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω] (y : FrPt Xo c Ω)
    (u : LB.Sec (PPx y.x)) (hu : ∀ s' : LB.Sec (PPx y.x), ∃! a : Ω, ∀ i, s'.f i = scal y.x a i * u.f i)
    (a : Ω) (ha : ∀ i, u.f i = scal y.x a i * y.s.f i) :
    hkTr Xo c p Ω y (scale y u hu) ((conj y.x y.x).symm (mulT Xo.univ.t.G (Over.mk y.x) p).left) ↔ a = 1 := by sorry
