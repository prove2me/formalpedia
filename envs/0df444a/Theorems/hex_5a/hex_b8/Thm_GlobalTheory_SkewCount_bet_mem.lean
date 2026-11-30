-- Prove2me | Theorems.hex_5a.hex_b8.Thm_GlobalTheory_SkewCount_bet_mem
-- name    : GlobalTheory.SkewCount.bet_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:51.821018+00:00
-- url     : https://prove2.me/theorems/5ab87fac-0fdf-5d2b-99bb-4ed0b0a7bf3f
-- title:
--   Skew Count: bet mem
-- statement:
--   The Skew Count construction uses the bet mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraFiniteCard.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraFiniteCard.lean#L63-L66

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraFiniteCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SkewCount
variable {R : Type} [CommRing R]
variable (τ : R →+* R) (k : Subring R) (w v : R)

theorem GlobalTheory.SkewCount.bet_mem (hk : ∀ x ∈ k, τ x = x) (hv : (w - τ w) * v = 1)
    (hdec : ∀ x : R, ∃ a ∈ k, ∃ b ∈ k, x = a + b * w) (x : R) : bet τ v x ∈ k := by sorry
