-- Prove2me | Theorems.hex_a9.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_mem_zeroLocus_smul_82854fefa391
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_mem_zeroLocus_smul_82854fefa391
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:19:04.070677+00:00
-- url     : https://prove2.me/theorems/a9db19b5-81f3-51ea-82d8-b7b1f9bc76f7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge mem zero Locus smul 82854fefa391: P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge mem zero Locus smul 82
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge mem zero Locus smul 82854fefa391 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge mem zero Locus smul 82854fefa391 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSum.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSum.lean#L40-L45

import Mathlib
import Definitions.hex_ea.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreSumSheet
import Definitions.hex_4f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartImageNull
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_8d.hex_75.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeC
import Definitions.hex_a7.hex_68.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemConePtsIffChartIdeal
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_87.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ComponentResBridge
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (Res logH)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {W : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {e : ℕ}
  (R : Res ι W e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
set_option linter.unusedSectionVars false

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_mem_zeroLocus_smul_82854fefa391 {J : Ideal (MvPolynomial (Σ k, ι k) ℂ)} (hJ : IsMultiHomogIdeal J) (c : K → ℂ)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ zeroLocus ℂ J) : (fun q => c q.1 * z q) ∈ zeroLocus ℂ J := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ComponentResBridge».«mem_zeroLocus_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_mem_zeroLocus_smul_82854fefa391
