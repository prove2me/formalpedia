-- Prove2me | Theorems.hex_ba.hex_4c.Thm_PositivityTheory_AdelicQuotientData_moderate_growth_of
-- name    : PositivityTheory.AdelicQuotientData.moderate_growth_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:33:23.108916+00:00
-- url     : https://prove2.me/theorems/ba4c3f2c-bc37-5bba-9781-1ffd60b78675
-- title:
--   Adelic Quotient Data: moderate growth of
-- statement:
--   The Adelic Quotient Data construction uses the moderate growth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/SquareIntegralBound.lean#L86-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/SquareIntegralBound.lean#L86-L228

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_11.hex_c6.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_SquareIntegralBound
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
open SquareIntegralBound

theorem PositivityTheory.AdelicQuotientData.moderate_growth_of : D0 → N0 → P2 → U0 → U2 → V1 → ThetaDecaying → M0 := by sorry
