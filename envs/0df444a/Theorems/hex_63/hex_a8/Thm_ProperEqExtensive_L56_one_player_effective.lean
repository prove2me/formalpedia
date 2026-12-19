-- Prove2me | Theorems.hex_63.hex_a8.Thm_ProperEqExtensive_L56_one_player_effective
-- name    : ProperEqExtensive.L56.one_player_effective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:24:46.020255+00:00
-- url     : https://prove2.me/theorems/63a87bbe-280a-59bb-8fbf-c42bc387acc7
-- title:
--   Effective Lemma 5.6 for one-player games (FIXP$_a$ form)
-- statement:
--   This is the effective form of Lemma 5.6, the form used in the FIXP$_a$ membership part of Theorem 5.7(1), proved for one-player extensive-form games.
--
--   Let $\Gamma$ be a one-player extensive-form game ($n=1$) with code $\langle\Gamma\rangle$. Let $\delta>0$ be rational with code $\langle\delta\rangle$, and write $L=|\langle\Gamma\rangle\langle\delta\rangle|$ for the total bit length.
--
--   **Claim.** There is a constant $k\in\mathbb N$ with the following property. Suppose $0<\epsilon\le 2^{-2^{L^k+k}}$ and $x$ is an $\epsilon$-sequentially proper equilibrium of $\Gamma$ in the sense of LP (4): $x\in X$, $x[\sigma]\ge(\epsilon/2)^{d}$ for all $\sigma$, and $x[\sigma]\le\epsilon\,x[\sigma']$ whenever $u^*(\sigma)<u^*(\sigma')$. Then there is a normal-form proper equilibrium $x^\star$ of $\Gamma$ with
--   $$
--   \|x-x^\star\|_2\le\frac{\delta}{2}.
--   $$
--
--   This is exactly the statement `ProperEqExtensive.FX.effective_bound`, restricted to games with a single player. The general multi-player statement relies on quantifier elimination over the reals. In the one-player case it follows from the linear rate $\|x-x^\star\|_2\le d^3\epsilon$, together with the facts that the number of sequences is at most $L$ and that $\delta\ge 2^{-L}$.
--
--   **Formalization Note** The parameter $k$ is chosen uniformly in $\Gamma$ and $\delta$. The predicates are those of `ProperEqExtensive_Seq`: `IsEpsSeqProperEqFloor`, `IsNFProperEqPoint` and `profDist`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.6 (PDF p. 17) and proof of Theorem 5.7(1) (PDF p. 18).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem one_player_effective : ∃ k : ℕ, ∀ (Γ : EFG), Γ.n = 1 → ∀ (δ : ℚ), 0 < δ → ∀ ε : ℝ, 0 < ε →
    ε ≤ (1 / 2 : ℝ) ^ (2 ^ ((Γ.enc ++ encRat δ).length ^ k + k)) →
    ∀ x : Γ.Profile, Γ.IsEpsSeqProperEqFloor ε x →
      ∃ xs : Γ.Profile, Γ.IsNFProperEqPoint xs ∧ Γ.profDist x xs ≤ δ / 2 := by sorry

end ProperEqExtensive.L56
