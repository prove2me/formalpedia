-- Prove2me | Theorems.hex_77.hex_9c.Thm_OAI_PiExponent_AdmissibleJetPackets_formalPackets_surjective_of_jetRestriction
-- name    : OAI.PiExponent.AdmissibleJetPackets.formalPackets_surjective_of_jetRestriction
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:58:01.81888+00:00
-- url     : https://prove2.me/theorems/779c4ec7-712d-5320-8b68-5a691f4f5adf
-- title:
--   Formal interpolation packets from surjective jet restriction
-- statement:
--   Surjectivity of the geometric restriction to the prescribed jets gives surjectivity onto the weighted coefficient packets at the chosen centers.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Jets/AdmissibleJetPackets.lean#L26-L48

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_98.hex_9f.Def_PiBaseB_Ampleness_AdmissibleBlowupGeometry
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights
import Definitions.hex_d9.hex_83.Def_PiBaseB_Jets_AdmissibleJetPackets

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleJetPackets
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.AdmissibleBlowupGeometry
open PiExponent.BlowupJetSurjectivity PiExponent.ExceptionalAffineChart
attribute [local irreducible] _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane
  _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal
  AffineJetCoefficientInterface.Frame AffineJetCoefficientInterface.Sections
  AffineJetCoefficientInterface.coefficient
variable (d : OAI.PiExponent.InterpolationDatum)

theorem formalPackets_surjective_of_jetRestriction (n : ℕ)
    (e : AffineJetCoefficientInterface.Frame (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d))
    (hjet : Function.Surjective (jetRestriction (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d) n)) :
    Function.Surjective (fun s j =>
      JetGeometry.rationalCoefficientPacket d.curveJetWeights (n * (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius)
        (FormalLogJet.formalJet (d.curveCenters j) (_root_.OAI.PiExponent.AdmissibleJetPackets.General.sectionPolynomial d n e s))) := by sorry

end PiExponent.AdmissibleJetPackets
end

end OAI
