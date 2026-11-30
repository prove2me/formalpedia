-- Prove2me | Theorems.hex_68.hex_54.Thm_GlobalTheory_ArcLie_snd_lf_comb
-- name    : GlobalTheory.ArcLie.snd_lf_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:13:50.499093+00:00
-- url     : https://prove2.me/theorems/68549751-4fbc-5305-b3e4-c00658a81007
-- title:
--   Arc Lie: snd lf comb
-- statement:
--   The Arc Lie construction uses the snd lf comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FrameMatrixHasSum.lean#L351-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FrameMatrixHasSum.lean#L351-L364

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom GlobalTheory.TanMod GlobalTheory.ArcQ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
variable {S : Type} [CommRing S] [Algebra c.F S]

theorem GlobalTheory.ArcLie.snd_lf_comb (y : FrPt Xo c S) (τ : E →+* ℂ) (a : Fin (Dw.mult τ) → S) (w) (hw : IsTanAt y.x w)
    (hc : IsCombAt y.x (y.u τ) a w) (V : Y.t.G.left.Opens) (hV : ⊤ ≤ unitAt Y (ptF y) ⁻¹ᵁ V) (f : Γ(Y.t.G.left, V)) :
    (valR (lf Y y w hw ≫ Y.m.φ) V f).snd = ∑ k, a k * (valR (lf Y y _ (y.tan τ k) ≫ Y.m.φ) V f).snd := by sorry
