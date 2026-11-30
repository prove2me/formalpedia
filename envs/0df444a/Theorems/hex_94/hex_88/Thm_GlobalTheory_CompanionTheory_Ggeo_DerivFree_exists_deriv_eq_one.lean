-- Prove2me | Theorems.hex_94.hex_88.Thm_GlobalTheory_CompanionTheory_Ggeo_DerivFree_exists_deriv_eq_one
-- name    : GlobalTheory.CompanionTheory.Ggeo.DerivFree.exists_deriv_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:19:04.116802+00:00
-- url     : https://prove2.me/theorems/9488856a-82f0-4be2-8de2-cb9f82b2a3cc
-- title:
--   Deriv Free: exists deriv eq one
-- statement:
--   The Deriv Free construction uses the exists deriv eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NilpotentDerivationRank.lean#L115-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NilpotentDerivationRank.lean#L115-L135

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

theorem GlobalTheory.CompanionTheory.Ggeo.DerivFree.exists_deriv_eq_one (p : ℕ) [Fact p.Prime] (D : Derivation k R R)
    (hnil : ∀ a : R, (⇑D)^[p] a = 0) (t : R) (ht : IsUnit ((⇑D)^[p - 1] t)) :
    ∃ z : R, D z = 1 := by sorry
