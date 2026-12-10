-- Prove2me | Theorems.hex_c0.hex_32.Thm_GlobalTheory_SecGlueInt_exists_sec_of_regular
-- name    : GlobalTheory.SecGlueInt.exists_sec_of_regular
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:43:41.787486+00:00
-- url     : https://prove2.me/theorems/c032e2fe-3138-5f2d-a415-7292615b0ed0
-- title:
--   Sec Glue Int: exists sec of regular
-- statement:
--   The Sec Glue Int construction uses the exists sec of regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntegerExponentSectionOfChartRegular.lean#L201-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntegerExponentSectionOfChartRegular.lean#L201-L227

import Mathlib
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KchMul
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_c1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ValuesEqOfCommonPoint
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSectionOfGenericValuesRegularOnCharts
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_ad.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegerExponentSectionOfChartRegular
import Theorems.hex_98.hex_98.Thm_GlobalTheory_LocTriv_comp_eq
import Theorems.hex_e4.hex_10.Thm_GlobalTheory_Reg_ChartCompat_away_inj
import Theorems.hex_8c.hex_48.Thm_GlobalTheory_Reg_ChartCompat_away_lift
import Theorems.hex_29.hex_cb.Thm_GlobalTheory_Reg_ChartCompat_comp_eq
import Theorems.hex_b7.hex_25.Thm_GlobalTheory_Reg_SecGlue_chart_comp
import Theorems.hex_20.hex_63.Thm_GlobalTheory_Reg_SecGlue_eq_of_fields
import Theorems.hex_a9.hex_b8.Thm_GlobalTheory_Reg_SecGlue_exists_sec_of_regular
import Theorems.hex_27.hex_09.Thm_GlobalTheory_SS_Extends_comp_eq
import Theorems.hex_d8.hex_71.Thm_GlobalTheory_ZV_ActsBy_comp_eq
import Theorems.hex_fe.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_TB_JGPf_comp_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.SecGlueInt
open GlobalTheory.Reg.ChartCompat (comp_eq away_lift away_inj)
open GlobalTheory.Reg.SecGlue (chart_comp eq_of_fields)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.SecGlueInt.exists_sec_of_regular : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), EvLaws Xo c → ∀ h : GenFrEx Xo c, Atlas h → ∀ (a : Ix Dw → ℤ) (b : ∀ Z : Comp Xo c, Om Z), (∀ C : FChart h, zchar a C.t * b C.Z ∈ C.R) → ∃ g ∈ GlobalTheory.AllWt.secZ Xo c a, ∀ Z, evC h Z g = b Z := by sorry
