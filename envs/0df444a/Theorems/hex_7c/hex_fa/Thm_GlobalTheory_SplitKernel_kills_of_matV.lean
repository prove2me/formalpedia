-- Prove2me | Theorems.hex_7c.hex_fa.Thm_GlobalTheory_SplitKernel_kills_of_matV
-- name    : GlobalTheory.SplitKernel.kills_of_matV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:15:37.671404+00:00
-- url     : https://prove2.me/theorems/7cfab7e6-6ccc-5ba3-a398-94c8dec0c354
-- title:
--   Split Kernel: kills of mat V
-- statement:
--   The Split Kernel construction uses the kills of mat V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SplitKernelFormalGroupOfRationalTorsion.lean#L345-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SplitKernelFormalGroupOfRationalTorsion.lean#L345-L366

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
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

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
variable {O : Type} [CommRing O] [StarRing O]

theorem GlobalTheory.SplitKernel.kills_of_matV [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
    (B : FB V d O) {n : ℕ} (mu mu' : Matrix (Fin n) (Fin n) O) (N M : ℕ) (hN : IsUnit (N : V))
    (hmu : mu' * mu = ((N * M : ℕ) : O) • (1 : Matrix (Fin n) (Fin n) O)) {S : Type} [CommRing S] [Algebra V S]
    (χ : PS V n d →ₐ[V] S) (h : ∀ b i, χ (matV B mu (fun j => pt V d j) b i) = 0) (b : Fin n) :
    ∃ ψ : PS V 1 d →ₐ[V] PS V n d, (∀ i, ψ (X (0, i)) = X (b, i)) ∧ (∀ f, evV ![pt V d b] f = ψ f) ∧
      ∀ i, χ (ψ (B.A.act (M : O) i)) = 0 := by sorry
