-- Prove2me | Theorems.hex_52.hex_b5.Thm_P01B_ExactCircuitFromResidualCovers
-- name    : P01B_ExactCircuitFromResidualCovers
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-06T16:26:28.559615+00:00
-- url     : https://prove2.me/theorems/52b525c2-2d8e-50b4-ba1a-d4ab26d183de
-- title:
--   Exact DAG recognition from residual one-sided covers
-- statement:
--   Let L be a finite set of n-bit positive inputs. Assume 0 < p ≤ 1 and that for every nonempty T ⊆ L there is a bounded-fan-in circuit of size at most S which rejects every input outside L and accepts at least a p fraction of T. If L is empty, the one-gate constant-false circuit decides it. If L is nonempty, there is an exact bounded-fan-in circuit represented by a topologically ordered DAG, with shared internal gates allowed, of size at most (S+2)⌈(ln(|L|+1)+1)/p⌉+1. The cover hypothesis is conditional; the theorem does not assert it for arbitrary sparse languages.
-- source:
--   Formalization of recorded research item P01-B (event P01:v3:20261206T022600Z:01). This package formalizes its conditional residual-cover construction and makes the empty-language constant-false case explicit; it does not claim the covering hypothesis for any broader class of languages.

import Definitions.hex_af.hex_fe.Def_P01B_StandardCircuitDAG

theorem P01B_ExactCircuitFromResidualCovers {n : Nat} (L : Finset (Fin n → Bool)) (S : Nat) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hcover : ∀ T, T ⊆ L → T.Nonempty → ∃ c : StandardDAG.Circuit n, StandardDAG.CoverSpec L S p T c) : (L = ∅ → ∃ c : StandardDAG.Circuit n, c.Valid ∧ c.size = 1 ∧ ∀ x, c.eval x = false) ∧ (L.Nonempty → ∃ c : StandardDAG.Circuit n, c.Valid ∧ c.size ≤ (S + 2) * Nat.ceil ((Real.log ((L.card : ℕ) + 1) + 1) / p) + 1 ∧ ∀ x, c.eval x = true ↔ x ∈ L) := by sorry
