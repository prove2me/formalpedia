-- Prove2me | Theorems.hex_83.hex_13.Thm_PositivityTheory_AdelicQuotientData_LastRowIntegral_continuous_sFin
-- name    : PositivityTheory.AdelicQuotientData.LastRowIntegral.continuous_sFin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:58.272517+00:00
-- url     : https://prove2.me/theorems/8313b79d-1ac2-541c-94d0-683c72d91055
-- title:
--   Last Row Integral: continuous s Fin
-- statement:
--   The Last Row Integral construction uses the continuous s Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LastRowIntegral.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LastRowIntegral.lean#L56-L57

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_a3.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LastRowIntegral
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.LastRowIntegral
open ValuativeRel
variable {E : Type} [Field E] [NumberField E]

theorem PositivityTheory.AdelicQuotientData.LastRowIntegral.continuous_sFin : Continuous (sFin E) := by sorry
