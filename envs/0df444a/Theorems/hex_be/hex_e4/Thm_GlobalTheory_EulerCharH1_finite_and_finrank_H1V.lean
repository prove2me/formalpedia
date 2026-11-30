-- Prove2me | Theorems.hex_be.hex_e4.Thm_GlobalTheory_EulerCharH1_finite_and_finrank_H1V
-- name    : GlobalTheory.EulerCharH1.finite_and_finrank_H1V
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:05:26.140725+00:00
-- url     : https://prove2.me/theorems/bee4aaaa-97b3-537d-8ad1-379f09bb8da0
-- title:
--   Euler Char H1: finite and finrank H1 V
-- statement:
--   The Euler Char H1 construction uses the finite and finrank H1 V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankH1DualPair.lean#L123-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankH1DualPair.lean#L123-L141

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_2d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMutuallyDualStableLatticesStatement
import Definitions.hex_39.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1LatticeIndexGrowthStatement
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrowthGaloisInvariantsModPrimePowerLatticeStatement
import Definitions.hex_30.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1ReductionIndexBoundDualStatement
import Definitions.hex_54.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1LatticeRankGrowthStatement
import Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1PeriodDatumStatement
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_65.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1DualPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.EulerCharH1

theorem GlobalTheory.EulerCharH1.finite_and_finrank_H1V : Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK →
    ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l), ∀ (K : FinExt l) (LL : Type) [Field LL]
    [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL],
    GoodO (Qp := ℚ_[l]) LL O → ∀ (A A' : GRep ↥(GK K) ℚ_[l] LL O)
    (m : A.V →ₗ[LL] A'.V →ₗ[LL] LL), IsDual1 (P.PD K) A.ρ A'.ρ m →
    Module.Finite LL (H1V A.ρ) ∧ finrank LL (H1V A.ρ) = finrank LL ↥(H0V A.ρ) +
      finrank LL ↥(H0V A'.ρ) + finrank ℚ_[l] ↥K.1 * finrank LL A.V := by sorry
