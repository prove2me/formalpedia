-- Prove2me | Theorems.hex_55.hex_01.Thm_GlobalTheory_CompanionTheory_PairParam_exists_invol
-- name    : GlobalTheory.CompanionTheory.PairParam.exists_invol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:06:37.425158+00:00
-- url     : https://prove2.me/theorems/55010ff5-6a5d-58b4-b197-06d5b59ab538
-- title:
--   Pair Param: exists invol
-- statement:
--   The Pair Param construction uses the exists invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImgEqOfInvariant.lean#L123-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImgEqOfInvariant.lean#L123-L181

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalIntertwining
import Definitions.hex_e2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImgEqOfInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix PositivityTheory.Rg.BcB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairParam

theorem GlobalTheory.CompanionTheory.PairParam.exists_invol {A : Type} (c : Set A → Set A) (hanti : Antitone c) (hinv : ∀ I, c (c I) = I) :
    ∃ ι : A → A, (∀ a, ι (ι a) = a) ∧ ∀ I, c I = (ι '' I)ᶜ := by sorry
