-- Prove2me | Theorems.hex_cc.hex_d1.Thm_Formalism_ELL_FormalGroupPointsHom_case_tan
-- name    : Formalism.ELL.FormalGroupPointsHom.case_tan
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:09:55.263894+00:00
-- url     : https://prove2.me/theorems/ccd17133-97e7-4ed8-ae26-4bf0303f686f
-- title:
--   Formal Group Points Hom: case tan
-- statement:
--   The Formal Group Points Hom construction uses the case tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/FormalGroupPointsHomDef.lean#L986-L1081
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/FormalGroupPointsHomDef.lean#L986-L1081

import Definitions.hex_64.hex_d4.Def_Formalism_EllipticTorsion_FormalGroupPointsParametrisation
import Definitions.hex_95.hex_41.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_ExistsUnitFactor
import Definitions.hex_5f.hex_22.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WPoint
import Definitions.hex_9d.hex_27.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WSubst
import Definitions.hex_eb.hex_c2.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WChord
import Definitions.hex_1d.hex_fc.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_NDeriv
import Definitions.hex_fb.hex_92.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_FormalGroupPointsHomDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL Formalism.ELL.FormalGroupPointsHom
open Formalism.ELL Formalism.G
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem Formalism.ELL.FormalGroupPointsHom.case_tan (hU : WSubstUnique.{u}) (hS : WChordSubst.{u}) {W : WeierstrassCurve K}
    {w : PowerSeries K} (hW : IntegralModel W) (hw : WFixed W w) (F : FormalGroup K)
    (hFi : IntegralMv F.toPowerSeries)
    (hch : ChordAt W w (MvPowerSeries.X 0) (MvPowerSeries.X 1) F.toPowerSeries) {a : K}
    (ha : ‖a‖ < 1) (hwa : evalPS w a ≠ 0) (hM : -2 + W.a₁ * a + W.a₃ * evalPS w a ≠ 0) :
    -(W.toAffine.addX (a / evalPS w a) (a / evalPS w a)
        ((3 * (a / evalPS w a) ^ 2 + 2 * W.toAffine.a₂ * (a / evalPS w a) + W.toAffine.a₄
          - W.toAffine.a₁ * (-1 / evalPS w a)) /
          (-1 / evalPS w a - W.toAffine.negY (a / evalPS w a) (-1 / evalPS w a)))) /
      W.toAffine.addY (a / evalPS w a) (a / evalPS w a) (-1 / evalPS w a)
        ((3 * (a / evalPS w a) ^ 2 + 2 * W.toAffine.a₂ * (a / evalPS w a) + W.toAffine.a₄
          - W.toAffine.a₁ * (-1 / evalPS w a)) /
          (-1 / evalPS w a - W.toAffine.negY (a / evalPS w a) (-1 / evalPS w a))) =
      evalMv2 F.toPowerSeries a a := by sorry
