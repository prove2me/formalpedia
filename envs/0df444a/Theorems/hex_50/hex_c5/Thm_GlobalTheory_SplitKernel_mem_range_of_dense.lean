-- Prove2me | Theorems.hex_50.hex_c5.Thm_GlobalTheory_SplitKernel_mem_range_of_dense
-- name    : GlobalTheory.SplitKernel.mem_range_of_dense
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:15:34.315354+00:00
-- url     : https://prove2.me/theorems/50c5fba8-00a1-5c4d-979d-c21ae2f16fb6
-- title:
--   Split Kernel: mem range of dense
-- statement:
--   The Split Kernel construction uses the mem range of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SplitKernelFormalGroupOfRationalTorsion.lean#L228-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SplitKernelFormalGroupOfRationalTorsion.lean#L228-L277

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModel
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesMemMapCOfCoeffMem
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitKernel
open IsLocalRing MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
variable {V : Type} [CommRing V] {d : ℕ}

theorem GlobalTheory.SplitKernel.mem_range_of_dense [IsLocalRing V] [IsNoetherianRing V] [IsAdicComplete (maximalIdeal V) V]
    {σ ι : Type} [Finite σ] (f : ι → MvPowerSeries σ V)
    (hf : ∃ M : ℕ, Ideal.span (Set.range (X : σ → MvPowerSeries σ (ResidueField V))) ^ M ≤
      Ideal.span (Set.range fun j => MvPowerSeries.map (residue V) (f j)))
    {Ω : Type} [CommRing Ω] [Algebra V Ω] (χ : MvPowerSeries σ V →ₐ[V] Ω) (hχ : ∀ j, χ (f j) = 0) :
    (∀ g, IsIntegral V (χ g)) ∧
      ((∀ (m : ℕ) (g : MvPowerSeries σ V), ∃ g', χ g' ∈ (algebraMap V Ω).range ∧
        g - g' ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ V)) ^ (m + 1)) →
        ∀ g, χ g ∈ (algebraMap V Ω).range) := by sorry
