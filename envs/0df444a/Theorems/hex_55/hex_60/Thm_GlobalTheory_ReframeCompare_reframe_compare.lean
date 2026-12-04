-- Prove2me | Theorems.hex_55.hex_60.Thm_GlobalTheory_ReframeCompare_reframe_compare
-- name    : GlobalTheory.ReframeCompare.reframe_compare
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:19:16.648794+00:00
-- url     : https://prove2.me/theorems/55604dac-7e97-50bb-8588-dc394ae13cfd
-- title:
--   Reframe Compare: reframe compare
-- statement:
--   The Reframe Compare construction uses the reframe compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/TanLinOfCombLinear.lean#L308-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/TanLinOfCombLinear.lean#L308-L319

import Mathlib
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointFieldFromTestRing
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrix
import Definitions.hex_c2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtGMulVec
import Definitions.hex_99.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TanLinOfCombLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ReframeCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)

theorem GlobalTheory.ReframeCompare.reframe_compare :
    (FrBaseChg Xo c ↔ BaseChangeField Xo c) ∧ (ReFrame Xo c ↔ ReframeIntFr Xo c) ∧
      (ReFrame Xo c ↔ ReframeIntegral Xo c) ∧ (XoNumPt Xo c ↔ PointNumberField Xo c) ∧
      (TanLin Xo ↔ CombLinearAt Xo c) ∧
      (∀ (S : Type) [CommRing S] [Algebra c.F S] (a : S) (y y' : FrPt Xo c S), SClause a y y' ↔ GenScal a y y') ∧
      (IntRebase Xo c ↔ LieRebase Xo c) ∧ (IntFrameGL Xo c ↔ IntDiagUnit Xo c) ∧ GenRatio Xo c ∧
      (XoNumPt Xo c ↔ FramedPointNumberField Xo c) ∧ (CombLinear → TanLin Xo) ∧ CombLinear ∧
      (Claims Xo c ↔ FrBaseChg Xo c ∧ ReFrame Xo c ∧ XoNumPt Xo c ∧ TanLin Xo ∧ IntDiagUnit Xo c ∧ CombLinear) ∧
      (Claims Xo c ↔ FrBaseChg Xo c ∧ ReFrame Xo c ∧ XoNumPt Xo c ∧ TanLin Xo ∧ IntDiagUnit Xo c) := by sorry
