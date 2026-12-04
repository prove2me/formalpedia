-- Prove2me | Theorems.hex_61.hex_b6.Thm_RootFieldNumerics_Ref_Zeros_homog_add
-- name    : RootFieldNumerics.Ref.Zeros.homog_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:27:17.404152+00:00
-- url     : https://prove2.me/theorems/61b6aecb-ee04-5800-8db9-5bfcf9b065da
-- title:
--   Zeros: homog add
-- statement:
--   The Zeros construction uses the homog add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/BirationalOfClosure.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/BirationalOfClosure.lean#L20-L26

import Mathlib
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Definitions.hex_54.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogRelationRatioReindex
import Definitions.hex_bf.hex_82.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioDivisorSupportEq
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_24.hex_cd.Def_Development_WeilBound_CoreStatements_FlagImmersions_BirationalOfClosure
import Theorems.hex_61.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Giv_aeval_eq_zero_of_mem_mCoordIdeal
import Theorems.hex_b7.hex_71.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_add_731519ef083f
import Theorems.hex_3a.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_mem_mCoordIdeal_of_aeval_eq_zero_ec494e73ff2d
import Theorems.hex_6b.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_add_2d3327af7291
import Theorems.hex_6c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_mem_mCoordIdeal_of_aeval_eq_zero_dc89286f7623
import Theorems.hex_ee.hex_67.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HilbertSamuel_P1_homog_add_f1425c4829bc
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref RootFieldNumerics.Ref.Zeros
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open GlobalTheory.CompanionTheory.Ar.Chg GlobalTheory.CompanionTheory.Ar.Chg.DegBlock
open GroundTheory.Heights₂.Heights.LowerBoundFree (mem_mCoordIdeal_of_aeval_eq_zero)
open GlobalTheory.CompanionTheory.Ar.Giv (aeval_eq_zero_of_mem_mCoordIdeal)
variable {K₀ K : Type} [Fintype K₀] [Fintype K] {J₀ : K₀ → Type} {J : K → Type} [∀ k, Fintype (J₀ k)]
  [∀ k, Fintype (J k)]

theorem RootFieldNumerics.Ref.Zeros.homog_add {f g : MRing J} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f + g) a := by sorry
