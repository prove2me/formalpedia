-- Prove2me | Theorems.hex_97.hex_99.Thm_GlobalTheory_CompanionTheory_FlagCent_commute_norm
-- name    : GlobalTheory.CompanionTheory.FlagCent.commute_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:37:11.292213+00:00
-- url     : https://prove2.me/theorems/9799d9c2-6009-47f5-9204-b18a6b528778
-- title:
--   Flag Cent: commute norm
-- statement:
--   The Flag Cent construction uses the commute norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwCentPreservesFlag.lean#L86-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwCentPreservesFlag.lean#L86-L100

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

theorem GlobalTheory.CompanionTheory.FlagCent.commute_norm (σ : K →+* K) (hσ : ∀ x, σ (σ x) = x) {d t : GL (Fin n) K}
    (ht : t ∈ twCent (thetaR σ n) d) :
    t * (d * thetaR σ n d) = (d * thetaR σ n d) * t := by sorry
