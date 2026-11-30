-- Prove2me | Theorems.hex_70.hex_7c.Thm_GlobalTheory_CompanionTheory_Ggeo_DerivFree_factorial_ne_zero_of_lt
-- name    : GlobalTheory.CompanionTheory.Ggeo.DerivFree.factorial_ne_zero_of_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:20:28.398262+00:00
-- url     : https://prove2.me/theorems/707c8cb4-49d3-55b6-b177-caabe373b133
-- title:
--   Deriv Free: factorial ne zero of lt
-- statement:
--   The Deriv Free construction uses the factorial ne zero of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NilpotentDerivationRank.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NilpotentDerivationRank.lean#L52-L57

import Mathlib
import Definitions.hex_d3.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NilpotentDerivationRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.DerivFree
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]

theorem GlobalTheory.CompanionTheory.Ggeo.DerivFree.factorial_ne_zero_of_lt (p : ℕ) [Fact p.Prime] [CharP k p] {j : ℕ} (hj : j < p) :
    ((j.factorial : ℕ) : k) ≠ 0 := by sorry
