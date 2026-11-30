-- Prove2me | Theorems.hex_b4.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_pairVal_smul_0e6442a0da60
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_pairVal_smul_0e6442a0da60
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:03:37.466956+00:00
-- url     : https://prove2.me/theorems/b4f117e9-6f5b-5f3b-82c0-8e81652b185f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res pair Val smul 0e6442a0da60: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res pair Val smul 0e6442a0da
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res pair Val smul 0e6442a0da60 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res pair Val smul 0e6442a0da60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResToAnalyticRes.lean#L395-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResToAnalyticRes.lean#L395-L411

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_pairVal_smul_0e6442a0da60 (m : ConeMetric ℂ (Ix κ)) {n : ℕ} {b b' : MvPolynomial (Ix κ) ℚ}
    (hb : ∃ f : MvPolynomial (Ix κ) ℤ, f.IsHomogeneous n ∧ b = map (Int.castRingHom ℚ) f)
    (hb' : ∃ f : MvPolynomial (Ix κ) ℤ, f.IsHomogeneous n ∧ b' = map (Int.castRingHom ℚ) f)
    {c : ℂ} (hc : c ≠ 0) (z : Ix κ → ℂ) : pairVal m n b b' (c • z) = pairVal m n b b' z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResToAnalyticRes».«pairVal_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_pairVal_smul_0e6442a0da60
