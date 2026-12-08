-- Prove2me | Theorems.hex_55.hex_2a.Thm_StabExtentRank_theorem_6_1
-- name    : StabExtentRank.theorem_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:09.25188+00:00
-- url     : https://prove2.me/theorems/552a6446-6896-5c59-bd70-97a226c5aab5
-- title:
--   Theorem 6.1 — uniform span and robust fidelity bounds
-- statement:
--   Let $V\subseteq\mathcal H_n$ be spanned by at most $k$ stabilizer states and $P_V$ the orthogonal projector onto $V$. Then for every vector $|\phi\rangle$,
--   $$\|P_V|\phi\rangle\|^2\le S(k)F_S(|\phi\rangle).\tag{6.1}$$
--   If $|\phi\rangle$ is normalized and $\chi_\delta(|\phi\rangle)\le k$ with $0\le\delta<1$, then
--   $$F_S(|\phi\rangle)\ge\frac{1-\delta^2}{S(k)}.\tag{6.2}$$
--
--   These are the fidelity forms of the rank–extent bound.
--
--   Differences from the source:
--   - encoding: P_V, the orthogonal projector onto V → any P with P² = P, P† = P and fixed space V; reason: the orthogonal projector exists and is unique
--   - encoding: (1 − δ²)/S(k) → real division, with value 0 at k = 0; reason: a normalized ϕ has χ_δ(ϕ) ≥ 1 for δ < 1, so k = 0 cannot occur
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Theorem 6.1, p. 19

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Theorem 6.1 (Uniform span and robust fidelity bounds; arXiv:2610.06819v1, p. 19). Let `V` be
spanned by at most `k` stabilizer states and `P_V` the orthogonal projector onto `V`; then
`‖P_V ϕ‖² ≤ S(k) F_S(ϕ)` for every vector `ϕ` (eq. (6.1)). If `ϕ` is normalized and
`χ_δ(ϕ) ≤ k` with `0 ≤ δ < 1`, then `F_S(ϕ) ≥ (1 - δ²)/S(k)` (eq. (6.2)). -/
theorem theorem_6_1 (n k : ℕ) :
    (∀ (m : ℕ), m ≤ k → ∀ (s : Fin m → QState n), (∀ j, IsStabilizerState (s j)) →
      ∀ P : Op n, IsOrthProj P (Submodule.span ℂ (Set.range s)) →
      ∀ ϕ : QState n, normSq (P *ᵥ ϕ) ≤ boundS k * stabFid ϕ) ∧
    (∀ ϕ : QState n, normSq ϕ = 1 → ∀ δ : ℝ, 0 ≤ δ → δ < 1 → approxRank δ ϕ ≤ k →
      (1 - δ ^ 2) / boundS k ≤ stabFid ϕ) := by sorry

end StabExtentRank
