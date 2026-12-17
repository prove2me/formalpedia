-- Prove2me | Theorems.hex_81.hex_f5.Thm_WangZeng2026_extend_two
-- name    : WangZeng2026.extend_two
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:56:54.080809+00:00
-- url     : https://prove2.me/theorems/81f53f12-f2a9-5602-bb9f-52b4433346fd
-- title:
--   Lemma 3 (r = 2): disjoint sets of minimum out-degree d1, d2 extend to a (d1,d2)-partition when δ+(D) >= d1 + d2 - 1
-- statement:
--   If d1, d2 >= 1, δ+(D) >= d1 + d2 - 1, and U1, U2 are disjoint with δ+(D[U1]) >= d1 and δ+(D[U2]) >= d2, then there is R ⊇ U1 disjoint from U2 with δ+(D[R]) >= d1 and δ+(D[V \ R]) >= d2.
-- source:
--   P. Wang and Q. Zeng, A linear bound for a digraph splitting problem of Alon, arXiv:2612.24977 (2026), Lemma 3

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib

namespace WangZeng2026

open Finset

theorem extend_two {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (d₁ d₂ : ℕ) (h₁ : 1 ≤ d₁) (h₂ : 1 ≤ d₂) (hd : MinOutGE D univ (d₁ + d₂ - 1))
    (U₁ U₂ : Finset V) (hdisj : Disjoint U₁ U₂) (hU₁ : MinOutGE D U₁ d₁)
    (hU₂ : MinOutGE D U₂ d₂) :
    ∃ R : Finset V, U₁ ⊆ R ∧ Disjoint R U₂ ∧ MinOutGE D R d₁ ∧ MinOutGE D (univ \ R) d₂ := by
  sorry

end WangZeng2026
