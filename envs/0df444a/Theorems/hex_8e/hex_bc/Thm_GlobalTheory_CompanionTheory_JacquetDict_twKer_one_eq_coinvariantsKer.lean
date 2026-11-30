-- Prove2me | Theorems.hex_8e.hex_bc.Thm_GlobalTheory_CompanionTheory_JacquetDict_twKer_one_eq_coinvariantsKer
-- name    : GlobalTheory.CompanionTheory.JacquetDict.twKer_one_eq_coinvariantsKer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:45:09.247722+00:00
-- url     : https://prove2.me/theorems/8ebc7930-a59e-5662-9a8b-dec0dfb851b7
-- title:
--   Jacquet Dict: tw Ker one eq coinvariants Ker
-- statement:
--   The Jacquet Dict construction uses the tw Ker one eq coinvariants Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetModuleEquivFoundation.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetModuleEquivFoundation.lean#L9-L19

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_61.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalStdBlocksEq
import Definitions.hex_34.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleEquivFoundation
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacquetDict

theorem GlobalTheory.CompanionTheory.JacquetDict.twKer_one_eq_coinvariantsKer {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (U : Subgroup G) :
    twKer ρ U 1 = Representation.Coinvariants.ker (ρ.comp U.subtype) := by sorry
