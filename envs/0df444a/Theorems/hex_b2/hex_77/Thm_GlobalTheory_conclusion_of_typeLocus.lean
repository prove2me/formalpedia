-- Prove2me | Theorems.hex_b2.hex_77.Thm_GlobalTheory_conclusion_of_typeLocus
-- name    : GlobalTheory.conclusion_of_typeLocus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:21:24.295026+00:00
-- url     : https://prove2.me/theorems/b277770c-f177-50f1-869c-70aaa32867ed
-- title:
--   Global Theory: conclusion of type Locus
-- statement:
--   The Global Theory construction uses the conclusion of type Locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConclusionOfLocalConditions.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConclusionOfLocalConditions.lean#L23-L35

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_10.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineRestrictFiniteExtensionJumps
import Definitions.hex_1a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontainePropertiesAllPlaces
import Definitions.hex_f3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StepsOfArtinReciprocityStatement
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTypeLocusStatement
import Definitions.hex_a4.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutBoundOfSteps
import Definitions.hex_90.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenUnitLeOfFamily
import Definitions.hex_d6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicValNatPowSubOneLe
import Definitions.hex_e9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConclusionOfLocalConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.CongruenceModules
open GlobalTheory

theorem GlobalTheory.conclusion_of_typeLocus {D : D7} (P : Pend D) (CT : ℕ)
    (hcut : ∀ (i : D.nd.Loc) (k : Fin 2), D.nd.l i = D.host.g k → ∀ π ∈ D.nd.Zgood i,
      ∃ (Xs : Set (D.nd.X i)) (β : Module.End (D.nd.O i) (D.nd.Mt i)) (b : D.nd.O i),
        CutAt i k π Xs β b ∧ TypeLocus P i k Xs)
    (hl5 : CongruenceAtTypePrimes (D := D) CT fun i k ρ eta => ∀ π ∈ D.nd.Zgood i, ∀ Xs : Set (D.nd.X i), π ∈ Xs →
      TypeLocus P i k Xs → LocalCongruenceBound CT eta i ρ π (vccCut i Xs π)) :
    CongruenceAtTypePrimes (D := D) CT (CongruenceLocalDecomposition CT) := by sorry
