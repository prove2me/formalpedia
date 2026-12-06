-- Prove2me | Theorems.hex_96.hex_ef.Thm_PositivityTheory_AdelicQuotientData_HeightBoundSetup_Setup_mw
-- name    : PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup.mw
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:57:33.739002+00:00
-- url     : https://prove2.me/theorems/96efca9d-309f-5857-b5cf-5ae75dccfdce
-- title:
--   Setup: mw
-- statement:
--   The Setup construction uses the mw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/HeightBoundSetup.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/HeightBoundSetup.lean#L68-L69

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e8.hex_99.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightBoundSetup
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
open PositivityTheory.AdelicQuotientData.HeightBoundSetup
variable {G Γ : Type*} [MeasurableSpace G]
variable {ν : Measure G} {D : G → ℝ} {H : G → ℂ} {T : ℝ → G → G} {r : Γ → G → G} {c C : ℝ}
open PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup
variable (S : Setup ν D H T r c C)
include S

theorem PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup.mw (z : ℂ) : Measurable fun g => H g * (D g : ℂ) ^ z := by sorry
