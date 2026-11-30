-- Prove2me | Theorems.hex_a1.hex_ff.Thm_PositivityTheory_Xgn_A_pull_exists_pow_mul_mem
-- name    : PositivityTheory.Xgn.A_pull_exists.pow_mul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:54.024598+00:00
-- url     : https://prove2.me/theorems/a1ff084c-24b6-51ce-8990-03caf95c8b2e
-- title:
--   A pull exists: pow mul mem
-- statement:
--   The A pull exists construction uses the pow mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/X_pull_exists.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/X_pull_exists.lean#L19-L51

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_20.hex_d6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullLine
import Definitions.hex_9e.hex_50.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_pull_exists
import Theorems.hex_75.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_locFree_baseChange
import Theorems.hex_c8.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_mem_spanOver_of_mem
import Theorems.hex_62.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_smul_mem_spanOver
import Theorems.hex_59.hex_c3.Thm_PositivityTheory_Xgn_A_pull_line_map_mem
import Theorems.hex_f9.hex_f4.Thm_PositivityTheory_Xgn_A_pull_line_mseg_join

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_pull_exists
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (restrictChart)
open ReciprocityTheory.ChartRestriction.G.Geo (div_mem_chartRing)
open PositivityTheory.Xgn.A_pull_line (comb mseg_join map_mem)
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC (smul_mem_spanOver mem_spanOver_of_mem locFree_baseChange)

theorem PositivityTheory.Xgn.A_pull_exists.pow_mul_mem {O Ω : Type} [CommRing O] [Field Ω] [Algebra O Ω] {K : Type} [Fintype K]
    {ι : K → Type} (x : (Σ k, ι k) → Ω) (s t : ∀ k, ι k) (hs : mseg x s ≠ 0) (a : Ω)
    (ha : a ∈ chartRing O (mseg x) s) :
    ∃ n : ℕ, (mseg x s / mseg x t) ^ n * a ∈ chartRing O (mseg x) t := by sorry
