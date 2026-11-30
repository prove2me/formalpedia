-- Prove2me | Theorems.hex_c9.hex_9e.Thm_GlobalTheory_CompanionTheory_ParabolicCompare_unipRad_stdBlocks_eq_unipotentRadical
-- name    : GlobalTheory.CompanionTheory.ParabolicCompare.unipRad_stdBlocks_eq_unipotentRadical
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:33:40.648125+00:00
-- url     : https://prove2.me/theorems/c99ea07e-ecd1-5b57-a5fe-1580bd66b76e
-- title:
--   Parabolic Compare: unip Rad std Blocks eq unipotent Radical
-- statement:
--   The Parabolic Compare construction uses the unip Rad std Blocks eq unipotent Radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentRadicalStdBlocksEq.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentRadicalStdBlocksEq.lean#L8-L30

import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_61.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalStdBlocksEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParabolicCompare

theorem GlobalTheory.CompanionTheory.ParabolicCompare.unipRad_stdBlocks_eq_unipotentRadical (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) :
    unipRad k (stdBlocks d hd) = GroundTheory.Automorphic.Parabolic.unipotentRadical k N (Zl.JC.blockIdx d hd) := by sorry
