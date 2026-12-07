-- Prove2me | Theorems.hex_a8.hex_0d.Thm_GlobalTheory_NefBound_hdim_twist_le_of_isIntegral
-- name    : GlobalTheory.NefBound.hdim_twist_le_of_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:56.411889+00:00
-- url     : https://prove2.me/theorems/a80d9db8-1d04-54a2-877e-b007698e6e86
-- title:
--   Nef Bound: hdim twist le of is Integral
-- statement:
--   The Nef Bound construction uses the hdim twist le of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NefNumerics/NefRiemannRoch/HigherCohomologyGrowthCoherent.lean#L37-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NefNumerics/NefRiemannRoch/HigherCohomologyGrowthCoherent.lean#L37-L74

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_38.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SupportPushforwardSubschemeSubset
import Definitions.hex_0e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensOfForallIsPsEff
import Definitions.hex_cd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLeGlobalSectionsDimLineBundlePow
import Definitions.hex_ff.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIntersectionNumberEqGenericRankMul
import Definitions.hex_d4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberEqGenericRankMulProjCurve
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_dc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafCohomologyDimTwistBoundOfShortExactStatement
import Definitions.hex_45.hex_69.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_HigherCohomologyGrowthStructureStatement
import Definitions.hex_8e.hex_e2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_HigherCohomologyGrowthTwist
import Definitions.hex_9d.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestFurther
import Definitions.hex_15.hex_86.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_HigherCohomologyGrowthCoherent
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
set_option autoImplicit false
noncomputable section
open GlobalTheory.VB

theorem GlobalTheory.NefBound.hdim_twist_le_of_isIntegral : ∀ (k : Type) [Field k] [Infinite k] (X : Scheme.{0}) [IsIntegral X] [Algebra k Γ(X, ⊤)], IsProjOver (strHom k X) → ∀ (d : ℕ) (L : LB X), IsNef k L → topologicalKrullDim X ≤ (d + 1 : ℕ) → (∀ (E : X.Modules) [IsFiniteQC E], suppDim E ≤ (d : ℕ) → ∀ j, 0 < j → (∃ C : ℕ, ∀ m : ℕ, hdim k (twist E (lbPow L m)) j ≤ C * (d * (m + 1) ^ (d - 1)))) → ∀ (G : X.Modules) [IsFiniteQC G], ∀ i, 0 < i → (∃ C : ℕ, ∀ m : ℕ, hdim k (twist G (lbPow L m)) i ≤ C * ((d + 1) * (m + 1) ^ d)) := by sorry
