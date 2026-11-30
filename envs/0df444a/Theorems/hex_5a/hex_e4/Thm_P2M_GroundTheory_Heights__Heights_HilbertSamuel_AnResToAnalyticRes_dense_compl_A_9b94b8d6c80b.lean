-- Prove2me | Theorems.hex_5a.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_dense_compl_A_9b94b8d6c80b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_dense_compl_A_9b94b8d6c80b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:24.49739+00:00
-- url     : https://prove2.me/theorems/5ae4e655-75cc-53c5-af9a-75fcebbbdb5b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res dense compl A 9b94b8d6c80b: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res dense compl A 9b94b8d6c8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res dense compl A 9b94b8d6c80b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res dense compl A 9b94b8d6c80b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResToAnalyticRes.lean#L264-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResToAnalyticRes.lean#L264-L281

import Mathlib
import Definitions.hex_99.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResToAnalyticRes
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_0d.hex_45.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntB
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResToAnalyticRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ]
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMDatum D Ω κ)
attribute [local instance] cs

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_dense_compl_A_9b94b8d6c80b : Dense {q : d.R.X | liftF d q ∈ mcPts (ι := GlobalTheory κ) d.J}ᶜ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResToAnalyticRes».«dense_compl_A» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_dense_compl_A_9b94b8d6c80b
