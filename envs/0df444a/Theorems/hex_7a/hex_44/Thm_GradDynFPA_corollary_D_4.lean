-- Prove2me | Theorems.hex_7a.hex_44.Thm_GradDynFPA_corollary_D_4
-- name    : GradDynFPA.corollary_D_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:48.019491+00:00
-- url     : https://prove2.me/theorems/7a44f45d-7a75-59cc-85bd-b744e43db4a8
-- title:
--   Corollary D.4 — when v₁ = v₂ + 1, buyer 1 bids outside {v₂ − 1, v₂} (or, if v₃ = v₂ and buyer 3 has low regret, outside {v₂}) with vanishing time-average probability
-- statement:
--   Let $N \ge 2$ buyers have positive integer values $v_1 \ge \dots \ge v_N$ with $v_1 = v_2 + 1$. There is a constant $C$, depending only on $N$ and $v$, with the following property. Let $T \ge 1$, let buyers 1 and 2 run online gradient ascent with their own positive non-increasing step sizes $\eta_{1t}, \eta_{2t}$ and let buyers $j \ge 3$ play arbitrary mixed strategies; write $E(T) = \sum_{i=1,2}\big(\frac{1}{T\eta_{iT}} + \frac1T\sum_{t \le T}\eta_{it}\big)$.
--   1. If $N = 2$, or $N > 2$ and $v_3 < v_2$: $\frac1T\sum_t\sum_{b_1 \notin\{v_2 - 1, v_2\}} x^t_1(b_1) \le C\,E(T)$.
--   2. If $N > 2$ and $v_3 = v_2$: $\frac1T\sum_t\sum_{b_1 \ne v_2} x^t_1(b_1) \le C\big(E(T) + \max(0, R_3(T))/T\big)$, where $R_3(T) = \sum_{t \le T}\sum_{b_3 \le v_2 - 2} x^t_3(b_3)\big(\mathbb E_{x^t_{-3}}[u_3(v_2 - 1, \cdot)] - \mathbb E_{x^t_{-3}}[u_3(b_3, \cdot)]\big)$ is buyer 3's regret against deviating uniformly to the bid $v_2 - 1$ ($= \sum_t\langle \nabla h_3^{\{0,\dots,v_2-2\}}(x^t_3), \nabla_3u_3(x^t)\rangle$ by (10)).
--
--   So both probabilities are $o(1)$ when $1/\eta_{iT}$, $\sum_t\eta_{it}$ (and, in case 2, buyer 3's regret $R_3(T)$) are $o(T)$.
--
--   Differences from the source:
--   - reading: Corollary D.4 / Proposition D.5 state no condition on the values → v₁ = v₂ + 1 is a hypothesis; reason: Appendix D.6 treats exactly this case (p. 40: "the case when v₁ = v₂ + 1"); for v₁ = v₂ Remark 2 gives an equilibrium at v₂ − 2, and the proof uses the payoffs 3, 2, 1 of the bids v₂ − 2, v₂ − 1, v₂
--   - reading: "1/η_{iT}, ∑_{t=1}^T η_{iT} = o(T)" → ∑_{t=1}^T η_{it}; reason: typo for the sum of the step sizes, as in Theorem 5.1
--   - generalization: "in time average buyer 1 chooses a bid ∉ {v₂ − 1, v₂} (resp. ≠ v₂) with probability o(1)" → explicit bounds C·E(T) and C(E(T) + max(0, R₃(T))/T), C depending only on N and v, for every T ≥ 1, step sizes, initial points and play of buyers j ≥ 3; reason: the proof route (Proposition D.3 with Theorem 3.2's assembly and Proposition 2.2) gives these bounds; they imply the o(1) claims under the printed o(T) hypotheses
--   - reading: "if buyer 3 also incurs o(T) regret against bidding v₂ − 1 uniformly" → R₃(T) = ∑_t ∑_{b₃ ≤ v₂−2} x₃ᵗ(b₃)(∇₃u₃(xᵗ)(v₂ − 1) − ∇₃u₃(xᵗ)(b₃)) enters the bound; buyer 3's algorithm is otherwise arbitrary; reason: the text before the corollary (p. 41) identifies it with ∑_t ⟨∇h₃(x₃ᵗ), ∇₃u₃(xᵗ)⟩, the regret against the uniform deviation to v₂ − 1 (10)
--   - reading: buyers 1 & 2 implement online gradient ascent → own step sizes for buyers 1 and 2; buyers j ≥ 3 unconstrained; reason: as in Theorem 5.1: separable potential, Proposition 3.1 with blocks {1}, {2}
--   - encoding: "N = 2 or N > 2 with v₃ < v₂"; "N > 2 with v₃ = v₂"; b₁ ∉ {v₂ − 1, v₂} → ∀ p3 (p3.val = 2), v p3 < v p2; ∀ p3 (p3.val = 2), v p3 = v p2 → …; b.val + 1 < v₂; reason: same cases and bid sets (b₁ ≤ v₁ − 1 = v₂)
--   - encoding: non-increasing step sizes (p. 7) → positive and non-increasing on t = 1, …, T; reason: 1/η_T appears in every bound, so positivity is implicit; only the T periods enter
--   - encoding: players outside the learning blocks choose mixed strategies arbitrarily, the first iterate is arbitrary → the statement quantifies over every sequence of profiles in X satisfying the OGA recursion for the learners on t = 1, …, T; reason: covers adaptive play of the other players and every initial point
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Corollary D.4, p. 41 (PDF 41); Appendix D.6, p. 40

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun
import Definitions.hex_d1.hex_5a.Def_GradDynFPA_fpaUtil

/-!
# Corollary D.4 — time-average guarantees in the edge case `v₁ = v₂ + 1`

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Corollary D.4, p. 41 (PDF 41).

Buyers are `Fin N` (buyer 1 is `0`, buyer 2 is `1`, buyer 3 is `2`); buyer `i` bids in `Fin (v i)`.
-/

namespace GradDynFPA

open Finset

/-- **Corollary D.4** (arXiv:2606.05108v1, p. 41). Let `N ≥ 2` buyers have positive integer values
`v₁ ≥ ⋯ ≥ v_N` with `v₁ = v₂ + 1`. There is a constant `C` (depending only on `N` and `v`) such that,
whenever buyers 1 and 2 run online gradient ascent for `T ≥ 1` periods with their own positive
non-increasing step sizes `η₁ₜ, η₂ₜ` and buyers `j ≥ 3` play arbitrarily, with
`E(T) = ∑_{i=1,2} (1/(T η_{iT}) + (1/T) ∑_{t ≤ T} η_{it})`:
1. if `N = 2`, or `N > 2` and `v₃ < v₂`, the time-average probability that buyer 1 bids
   `b₁ ∉ {v₂ − 1, v₂}` is at most `C · E(T)`;
2. if `N > 2` and `v₃ = v₂`, the time-average probability that buyer 1 bids `b₁ ≠ v₂` is at most
   `C (E(T) + max(0, R₃(T))/T)`, where
   `R₃(T) = ∑_{t ≤ T} ∑_{b₃ ≤ v₂ − 2} x₃ᵗ(b₃) (E_{x₋₃ᵗ}[u₃(v₂ − 1, ·)] − E_{x₋₃ᵗ}[u₃(b₃, ·)])` is buyer 3's
   regret against deviating uniformly to the bid `v₂ − 1`
   (`= ∑_t ⟨∇h₃^{{0,…,v₂−2}}(x₃ᵗ), ∇₃u₃(xᵗ)⟩`, by (10)).
So both probabilities are `o(1)` when `1/η_{iT}`, `∑_t η_{it}` (and, in case 2, `R₃(T)`) are `o(T)`. -/
theorem corollary_D_4 (N : ℕ) (hN : 2 ≤ N) (v : Fin N → ℕ) (hv : ∀ i, 1 ≤ v i)
    (hmono : Antitone v) (p1 p2 : Fin N) (hp1 : p1.val = 0) (hp2 : p2.val = 1)
    (hv12 : v p1 = v p2 + 1) :
    ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ (η : Fin 2 → ℕ → ℝ) (x : ℕ → Profile (fun i => Fin (v i))),
      IsOGARun (fpaUtil v) (fpaBlocks N) η T x →
        ((∀ p3 : Fin N, p3.val = 2 → v p3 < v p2) →
          (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T,
              ∑ b ∈ univ.filter (fun b : Fin (v p1) => b.val + 1 < v p2),
                x t p1 b ≤
            C * ∑ k : Fin 2, (1 / ((T : ℝ) * η k T) + (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, η k t)) ∧
        (∀ p3 : Fin N, p3.val = 2 → v p3 = v p2 →
          (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T,
              ∑ b ∈ univ.filter (fun b : Fin (v p1) => b.val ≠ v p2),
                x t p1 b ≤
            C * (∑ k : Fin 2, (1 / ((T : ℝ) * η k T) + (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, η k t) +
              max 0 (∑ t ∈ Icc 1 T,
                ∑ b3 ∈ univ.filter (fun b : Fin (v p3) => b.val + 2 ≤ v p2),
                  x t p3 b3 *
                    ((∑ b' ∈ univ.filter (fun b : Fin (v p3) => b.val + 1 = v p2),
                        utilGrad (fpaUtil v) p3 (x t) b') -
                      utilGrad (fpaUtil v) p3 (x t) b3)) / (T : ℝ))) := by sorry

end GradDynFPA
