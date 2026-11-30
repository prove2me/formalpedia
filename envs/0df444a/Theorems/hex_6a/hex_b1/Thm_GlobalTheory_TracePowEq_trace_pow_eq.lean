-- Prove2me | Theorems.hex_6a.hex_b1.Thm_GlobalTheory_TracePowEq_trace_pow_eq
-- name    : GlobalTheory.TracePowEq.trace_pow_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:41:20.258625+00:00
-- url     : https://prove2.me/theorems/6ab1c28b-c3c2-48e4-bc56-8c4ca4078abe
-- title:
--   Trace Pow Eq: trace pow eq
-- statement:
--   The Trace Pow Eq construction uses the trace pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowEq.lean#L7-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowEq.lean#L7-L51

import Mathlib
import Definitions.hex_56.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TracePowEq
open Matrix

theorem GlobalTheory.TracePowEq.trace_pow_eq {A : Type} [Ring A] [Algebra ℂ A] {n m : ℕ}
    (E : Fin n → Fin n → A) (E' : Fin m → Fin m → A)
    (P : Matrix (Fin m) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin m) ℂ)
    (hPQ : P * Q = (1 : Matrix (Fin m) (Fin m) ℂ))
    (hQP : Q * P = (1 : Matrix (Fin n) (Fin n) ℂ))
    (h : ∀ (a b : Fin m), E' a b = ∑ c : Fin n, ∑ d : Fin n, (Q c a * P b d) • E c d) (k : ℕ) :
    ∑ c : Fin m, ((Matrix.of : (Fin m → Fin m → A) → Matrix (Fin m) (Fin m) A) E' ^ k) c c
      = ∑ c : Fin n, ((Matrix.of : (Fin n → Fin n → A) → Matrix (Fin n) (Fin n) A) E ^ k) c c := by sorry
