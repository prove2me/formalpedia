-- Prove2me | Theorems.hex_4b.hex_e1.Thm_GlobalTheory_CompanionTheory_FlagCent_img_one
-- name    : GlobalTheory.CompanionTheory.FlagCent.img_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:55:44.283559+00:00
-- url     : https://prove2.me/theorems/4be1e85a-5527-58b6-b760-e1500897a5b6
-- title:
--   Flag Cent: img one
-- statement:
--   The Flag Cent construction uses the img one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwCentPreservesFlag.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwCentPreservesFlag.lean#L14-L15

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlagCent
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.FlagCent.img_one (W : Submodule K (Fin n → K)) : img (1 : GL (Fin n) K) W = W := by sorry
