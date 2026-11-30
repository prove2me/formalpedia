-- Prove2me | Theorems.hex_68.hex_fd.Thm_GlobalTheory_CompanionTheory_Jp_RedRank_iD_eq_rank
-- name    : GlobalTheory.CompanionTheory.Jp.RedRank.iD_eq_rank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:54:26.473138+00:00
-- url     : https://prove2.me/theorems/68fd7639-5299-53b2-8d88-c9e2e12b1320
-- title:
--   Red Rank: i D eq rank
-- statement:
--   The Red Rank construction uses the i D eq rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionCorankEqRankLowerLeft.lean#L116-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionCorankEqRankLowerLeft.lean#L116-L170

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_d0.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionCorankEqRankLowerLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.RedRank

theorem GlobalTheory.CompanionTheory.Jp.RedRank.iD_eq_rank : ∀ (O L : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L] [IsFractionRing O L]
    (n : ℕ) (ϖ : O), Irreducible ϖ → ∀ w : Lˣ, (w : L) = algebraMap O L ϖ →
    ∀ (κ : GL (Ix n) O) (h : GL (Ix n) (IsLocalRing.ResidueField O)), IsRed (O := O) w κ h →
      iD h = (lowerLeftBlock (resK κ)).rank := by sorry
