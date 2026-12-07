-- Prove2me | Theorems.hex_d4.hex_4c.Thm_GlobalTheory_interNum_cons_nef_ample_nonneg
-- name    : GlobalTheory.interNum_cons_nef_ample_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:21:04.084027+00:00
-- url     : https://prove2.me/theorems/d44c3c9b-eb43-5bea-a0e9-97e690c6c780
-- title:
--   Global Theory: inter Num cons nef ample nonneg
-- statement:
--   The Global Theory construction uses the inter Num cons nef ample nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NefNumerics/NefRiemannRoch/IntersectionNefAmpleNonneg.lean#L24-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NefNumerics/NefRiemannRoch/IntersectionNefAmpleNonneg.lean#L24-L71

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
import Definitions.hex_46.hex_23.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_IntersectionNumberNonnegEffective
import Definitions.hex_bf.hex_f1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_IntersectionNefAmpleNonneg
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory

theorem GlobalTheory.interNum_cons_nef_ample_nonneg :
    ∀ (k : Type) [Field k] [Infinite k] (X : Scheme.{0}) [Algebra k Γ(X, ⊤)], IsProjOver (strHom k X) → ∀ (d : ℕ) (F : X.Modules) [IsFiniteQC F], suppDim F ≤ (d + 1 : ℕ) → ∀ (N : LB X) (P : Fin d → LB X), IsNef k N → (∀ i, IsAmpleLB (P i)) → 0 ≤ interNum k F (Fin.cons N P : Fin (d + 1) → LB X) := by sorry
