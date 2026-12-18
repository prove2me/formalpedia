-- Prove2me | Theorems.hex_a3.hex_a2.Thm_ProperEqExtensive_lemma_3_4
-- name    : ProperEqExtensive.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:58.277714+00:00
-- url     : https://prove2.me/theorems/a3a28b98-3529-56f4-a9e1-a109dd867f5f
-- title:
--   Lemma 3.4 — the correction term δ preserves the strict ũ-order of vertices (corrected: y = 1 excluded when ‖w‖₁ = 1)
-- statement:
--   In the Partition game of the proof of Theorem 3.3, for vertices $s,s'$ of $X$ with $\tilde u(s)>\tilde u(s')$, $u(s,y)>u(s',y)$ for every $y\in[0,1]$, except $y=1$ when $\|w\|_1=1$.
--
--   Differences from the source:
--   - correction: for all y → for every y ∈ [0,1] except y = 1 when ‖w‖₁ = 1; reason: false exactly there: w = (1), s = ⊥ = (1,0), s′ = (0,−1) give ũ(⊥) = −1/2 > −1 = ũ(s′) but u(⊥,1) = u(s′,1) = −2/3 (⊥ against ⟨w,z⟩ = −1 needs 1/2 > y/(1+‖w‖₁)); the proof's "0 ≤ δ ≤ 1/3" fails at ⊥ (δ(⊥) < 0); the lemma is applied to y* of a fully mixed ε-proper equilibrium, which lies in (0,1)
--   - reading: s, s′ ∈ S (pure strategies of player 1) → s, s′ extreme points of X; reason: S is the vertex set of X (§2.1)
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Lemma 3.4, p. 9 (PDF 11)

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Lemma 3.4, p. 9 (PDF 11) (corrected: `y = 1` excluded when `‖w‖₁ = 1`):
in the Partition game, for vertices `s, s'` of `X`, `ũ(s) > ũ(s')` implies `u(s, y) > u(s', y)`
for every `y ∈ [0, 1]`, except `y = 1` when `‖w‖₁ = 1` (there `⊥` and `(0, z)` with `⟨w,z⟩ = −1`
tie, e.g. for `w = (1)`). -/
theorem lemma_3_4 {d : ℕ} (w : Fin d → ℤ) (s s' : Fin (d + 1) → ℝ)
    (hs : s ∈ Set.extremePoints ℝ (partX w)) (hs' : s' ∈ Set.extremePoints ℝ (partX w))
    (h : partUtilde w s' < partUtilde w s) :
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 → (y = 1 → wnorm1 w ≠ 1) → partU w s' y < partU w s y := by sorry

end ProperEqExtensive
