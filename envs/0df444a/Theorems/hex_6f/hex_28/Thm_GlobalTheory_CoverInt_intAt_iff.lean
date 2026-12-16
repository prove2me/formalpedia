-- Prove2me | Theorems.hex_6f.hex_28.Thm_GlobalTheory_CoverInt_intAt_iff
-- name    : GlobalTheory.CoverInt.intAt_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:11:01.247916+00:00
-- url     : https://prove2.me/theorems/6f281bbc-e4b4-578c-8be4-5de0769f92ec
-- title:
--   Cover Int: int At iff
-- statement:
--   The Cover Int construction uses the int At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NvalNonnegIff.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NvalNonnegIff.lean#L29-L38

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_61.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntFrBelow
import Definitions.hex_3f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteExtensionIntegralFramedPointLiftCove
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameAfterExtIffAnd
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NvalNonnegIff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_6f.hex_99.Thm_Formalism_IndefR_Seed_FrmC_intAt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverInt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}

theorem GlobalTheory.CoverInt.intAt_iff {Xo : Moduli Dw l} {c : Coeff l} (f : Rul Xo c) :
    IntAt Xo c f ↔ ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io), y.IsAlg →
      evI y f ≠ 0 → 0 ≤ vV T.V (evI y f) := by sorry
