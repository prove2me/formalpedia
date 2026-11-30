-- Prove2me | Theorems.hex_9d.hex_fc.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l5
-- name    : Formalism.MainNotions.Gaps.LocalGlobalPassage.l5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:38:47.652245+00:00
-- url     : https://prove2.me/theorems/9dfc0d7d-b7d8-5cd7-b67f-49eeb61c34a9
-- title:
--   Local Global Passage: l5
-- statement:
--   The Local Global Passage construction uses the l5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/WeightParameterMemUnitInterval.lean#L1207-L1280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/WeightParameterMemUnitInterval.lean#L1207-L1280

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_78.hex_e6.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_isLatIn_cut
import Theorems.hex_fd.hex_f1.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_mem_sc_inv
import Theorems.hex_35.hex_06.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_qlen_anti_right
import Theorems.hex_88.hex_ea.Thm_PI_PrimeLogOverPWork_l5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
open Formalism.EigenvalueLevelCeiling Formalism.DivisionValues
open Formalism.EigenvalueLevelCeiling.ThreeFormsAlt (mem_sc_inv isLatIn_cut qlen_anti_right)
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [StarRing K] [Algebra K0 K]
  {Z0 : Type} [AddCommGroup Z0] [Module K0 Z0] [FiniteDimensional K0 Z0] [Module (𝓞 K0) Z0] [IsScalarTower (𝓞 K0) K0 Z0]
  {n : ℕ}

theorem Formalism.MainNotions.Gaps.LocalGlobalPassage.l5 (ι : Z0 →ₗ[K0] (Fin n → K))
    (hind : ∀ (m : ℕ) (b : Fin m → Z0), LinearIndependent K0 b → LinearIndependent K fun a => ι (b a))
    (htop : Submodule.span K (Set.range ι) = ⊤) (M0 N0 : Submodule (𝓞 K0) Z0) (hMfg : M0.FG)
    (hM : Submodule.span K0 (M0 : Set Z0) = ⊤) (hN : Submodule.span K0 (N0 : Set Z0) = ⊤) (hNM : N0 ≤ M0)
    (v : HeightOneSpectrum (𝓞 K)) (e0 : ℤ) (ρ : ℝ) (E : ℕ)
    (hE : (E : ℤ) = (v.asIdeal.ramificationIdx (𝓞 K0) : ℤ) * e0)
    (h : ∀ W0 : Submodule K0 Z0,
      (lidx (v.under (𝓞 K0)).asIdeal (M0 ⊓ W0.restrictScalars (𝓞 K0)) (N0 ⊓ W0.restrictScalars (𝓞 K0)) : ℝ) ≤
        (e0 : ℝ) * (finrank K0 W0 : ℝ) + ρ)
    (Th : Submodule (𝓞 K) (Fin n → K)) (hTh : up ι N0 ≤ Th) :
    RemOK v (up ι M0) Th E ((v.asIdeal.ramificationIdx (𝓞 K0) : ℝ) * ρ) := by sorry
