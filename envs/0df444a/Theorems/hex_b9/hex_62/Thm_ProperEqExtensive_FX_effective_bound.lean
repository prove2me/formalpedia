-- Prove2me | Theorems.hex_b9.hex_62.Thm_ProperEqExtensive_FX_effective_bound
-- name    : ProperEqExtensive.FX.effective_bound
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-19T01:50:36.858863+00:00
-- url     : https://prove2.me/theorems/b962bcf6-582b-5348-9a83-0cba91339269
-- title:
--   Effective Lemma 5.6: doubly-exponentially small trembles give $\delta$-near proper equilibria
-- statement:
--   This is the effective form of Lemma 5.6 of the source, specialized to extensive-form games: sequentially proper equilibria with a doubly exponentially small tremble are close to exact normal-form proper equilibria.
--
--   Let $\Gamma$ be an extensive-form game in sequence form, with code $\langle\Gamma\rangle$, and let $\delta>0$ be rational, with code $\langle\delta\rangle$. Write $L=|\langle\Gamma\rangle\langle\delta\rangle|$ for the total bit length.
--
--   **Claim.** There is a constant $k\in\mathbb N$, independent of $\Gamma$ and $\delta$, with the following property. Suppose $0<\epsilon\le 2^{-2^{L^k+k}}$ and $x$ is an $\epsilon$-sequentially proper equilibrium of $\Gamma$ in the sense of LP (4): every player's strategy satisfies $x_i[\sigma]\ge(\epsilon/2)^{d_i}$, and $x_i[\sigma]\le\epsilon\,x_i[\sigma']$ whenever $u_i^*(\sigma)<u_i^*(\sigma')$. Then there is a normal-form proper equilibrium $x^\star$ of $\Gamma$ with
--   $$
--   \|x-x^\star\|_2\le\frac{\delta}{2}.
--   $$
--
--   The source states Lemma 5.6 for any circuit family $F_\epsilon$ with $|G|$ gates on a $d$-dimensional polyhedral domain. Every $\epsilon'$-almost fixed point of $F_\epsilon$ is $\delta$-close to a limit point of fixed points of $F_{\epsilon''}$ as $\epsilon''\to0^+$, provided $\epsilon,\epsilon'\ge\delta^{2^{O(d^3|G|)}}$ are sufficiently small. The proof follows Etessami et al. (2014, Lemma 4), via quantifier elimination over the reals. Applied to the circuit of Lemma 5.4, whose fixed points are the $\epsilon$-sequentially proper equilibria and whose size is polynomial in $L$, together with Theorem 4.2, this gives the claim. Note that $\delta^{2^{\mathrm{poly}(L)}}\ge 2^{-2^{L^k+k}}$ for a suitable $k$. Combined with the circuit construction, this is the step behind part (1) of Theorem 5.7, FIXP$_a$ membership.
--
--   **Formalization Note** `Γ.IsEpsSeqProperEqFloor ε x` is the LP (4) form of an $\epsilon$-sequentially proper equilibrium, `Γ.IsNFProperEqPoint` is a normal-form proper equilibrium in expectation, and `Γ.profDist` is the Euclidean distance between profiles. The qualitative version, with no explicit $\epsilon$, is `L56.near_of_small_eps`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.6 (PDF p. 17) and its proof via Etessami et al. 2014, Lemma 4; Lemma 5.4 (PDF p. 16); Theorem 4.2 (PDF p. 12); proof of Theorem 5.7(1) (PDF p. 18).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.FX

open ProperEqExtensive

theorem effective_bound : ∃ k : ℕ, ∀ (Γ : EFG) (δ : ℚ), 0 < δ → ∀ ε : ℝ, 0 < ε →
    ε ≤ (1 / 2 : ℝ) ^ (2 ^ ((Γ.enc ++ encRat δ).length ^ k + k)) →
    ∀ x : Γ.Profile, Γ.IsEpsSeqProperEqFloor ε x →
      ∃ xs : Γ.Profile, Γ.IsNFProperEqPoint xs ∧ Γ.profDist x xs ≤ δ / 2 := by sorry

end ProperEqExtensive.FX
