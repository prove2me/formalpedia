-- Prove2me | Theorems.hex_a5.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_blockNonzero_iff_eea1b039da32
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_blockNonzero_iff_eea1b039da32
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:29.224319+00:00
-- url     : https://prove2.me/theorems/a5f2b8db-79cc-50da-afb1-b2eb601d6061
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res block Nonzero iff eea1b039da32: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res block Nonzero iff ee
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res block Nonzero iff eea1b039da32 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res block Nonzero iff eea1b039da32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResToAnalyticRes.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResToAnalyticRes.lean#L44-L52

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_blockNonzero_iff_eea1b039da32 {z : Ix κ → ℂ} : (∀ k : Unit, ∃ i, z ⟨k, i⟩ ≠ 0) ↔ z ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResToAnalyticRes».«blockNonzero_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_blockNonzero_iff_eea1b039da32
