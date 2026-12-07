-- Prove2me | Theorems.hex_c1.hex_c5.Thm_PositivityTheory_AdelicQuotientData_VectorMeasureTranspose_mulVec_eq
-- name    : PositivityTheory.AdelicQuotientData.VectorMeasureTranspose.mulVec_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:32:03.286414+00:00
-- url     : https://prove2.me/theorems/c1c530c2-946e-5a7a-b753-774e7d7f4d74
-- title:
--   Vector Measure Transpose: mul Vec eq
-- statement:
--   The Vector Measure Transpose construction uses the mul Vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/VectorMeasureTranspose.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/VectorMeasureTranspose.lean#L42-L48

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_3e.hex_56.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_VectorMeasureTranspose
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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
open PositivityTheory.AdelicQuotientData.VectorMeasureTranspose
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.VectorMeasureTranspose.mulVec_eq (g : GA E k) (F : (Fin k → Ad E) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F (g.val *ᵥ x) ∂vecMeasure E (Fin k) = ENNReal.ofReal (Dt g)⁻¹ * ∫⁻ x, F x ∂vecMeasure E (Fin k) := by sorry
