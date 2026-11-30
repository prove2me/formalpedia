-- Prove2me | Theorems.hex_8d.hex_aa.Thm_GlobalTheory_CompanionTheory_Ggeo_DerivFree_iter_sub
-- name    : GlobalTheory.CompanionTheory.Ggeo.DerivFree.iter_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:03.375494+00:00
-- url     : https://prove2.me/theorems/8daa96d7-8cbb-4210-a742-bfa95c6d80db
-- title:
--   Deriv Free: iter sub
-- statement:
--   The Deriv Free construction uses the iter sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NilpotentDerivationRank.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NilpotentDerivationRank.lean#L36-L42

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

theorem GlobalTheory.CompanionTheory.Ggeo.DerivFree.iter_sub (D : Derivation k R R) (n : ℕ) (a b : R) :
    (⇑D)^[n] (a - b) = (⇑D)^[n] a - (⇑D)^[n] b := by sorry
