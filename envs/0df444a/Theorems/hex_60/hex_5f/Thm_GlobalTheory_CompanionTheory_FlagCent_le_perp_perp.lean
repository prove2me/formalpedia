-- Prove2me | Theorems.hex_60.hex_5f.Thm_GlobalTheory_CompanionTheory_FlagCent_le_perp_perp
-- name    : GlobalTheory.CompanionTheory.FlagCent.le_perp_perp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:55:41.017203+00:00
-- url     : https://prove2.me/theorems/605f0505-4fab-58ec-8ff1-9011ff8a97d4
-- title:
--   Flag Cent: le perp perp
-- statement:
--   The Flag Cent construction uses the le perp perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwCentPreservesFlag.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwCentPreservesFlag.lean#L48-L52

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

theorem GlobalTheory.CompanionTheory.FlagCent.le_perp_perp (σ : K →+* K) (hσ : ∀ x, σ (σ x) = x) (W : Submodule K (Fin n → K)) :
    W ≤ perp σ (perp σ W) := by sorry
