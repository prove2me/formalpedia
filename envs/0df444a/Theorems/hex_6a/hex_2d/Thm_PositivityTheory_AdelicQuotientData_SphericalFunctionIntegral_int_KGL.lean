-- Prove2me | Theorems.hex_6a.hex_2d.Thm_PositivityTheory_AdelicQuotientData_SphericalFunctionIntegral_int_KGL
-- name    : PositivityTheory.AdelicQuotientData.SphericalFunctionIntegral.int_KGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:40:41.664212+00:00
-- url     : https://prove2.me/theorems/6a2db50a-3fb1-55e2-9b21-25e0cdedd28a
-- title:
--   Spherical Function Integral: int KGL
-- statement:
--   The Spherical Function Integral construction uses the int KGL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/SphericalIntegralStep.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/SphericalIntegralStep.lean#L31-L40

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_85.hex_10.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GeneralLinearEntryConvergence
import Definitions.hex_8c.hex_a1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_SphericalIntegralStep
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
open PositivityTheory.AdelicQuotientData.SphericalFunctionIntegral
open Formalism.UG GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.LFun Formalism.L2.Host
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.SphericalFunctionIntegral.int_KGL (w : Pl E) {x : GL (Fin k) (w.adicCompletion E)}
    (hx : x ∈ GLnLocal.integralGL (w.adicCompletion E) k) : x ∈ KGL w k := by sorry
