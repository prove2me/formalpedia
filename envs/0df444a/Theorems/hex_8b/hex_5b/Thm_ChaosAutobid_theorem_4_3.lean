-- Prove2me | Theorems.hex_8b.hex_5b.Thm_ChaosAutobid_theorem_4_3
-- name    : ChaosAutobid.theorem_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:16.796846+00:00
-- url     : https://prove2.me/theorems/8b5ba24a-59d5-53f4-8941-d20fdd1ce72b
-- title:
--   Theorem 4.3 — Li–Yorke chaos of the entropic dynamics (7) on the symmetric instances (9) for η ≥ max{1, ln(3v−1)/(v−1)}
-- statement:
--   **Theorem 4.3** (autobidding dynamics can exhibit Li–Yorke chaos). For every $v > 1$ (the symmetric instances (9), an infinite class) and every learning rate $\eta \ge \max\{1, \ln(3v-1)/(v-1)\}$: the instance is symmetric; the diagonal is invariant under (7), whose update at $(m, m)$, $m > 0$, is $(F(m), F(m))$ with $F(m) = m e^{\eta(v - m)}$; and $F$ exhibits Li–Yorke chaos on $(0, \infty)$: it has a periodic point of every least period $t = 1, 2, \dots$, and an uncountable set $S$ containing no periodic point such that $\limsup_t |F^t(p) - F^t(q)| > 0$ and $\liminf_t |F^t(p) - F^t(q)| = 0$ for distinct $p, q \in S$, and $\limsup_t |F^t(p) - F^t(q)| > 0$ for $p \in S$ and every periodic $q$.
--
--   Differences from the source:
--   - generalization: there is an infinite class of symmetric autobidding instances → every instance (9) with v > 1, with every learning rate η ≥ max{1, ln(3v − 1)/(v − 1)}; reason: the paper's class (§4.1 and Lemma 4.2); the explicit family is infinite, so the statement implies the printed existence
--   - reading: 'the dynamical system (7) exhibits Li–Yorke chaos' → the diagonal is invariant with map F computed from (7), F(m) = m e^{η(v − m)} for m > 0, and F satisfies the conclusion of Theorem A.1 on J = (0, ∞); reason: §4.1 reduces the symmetric system to the one-dimensional map F on the diagonal; A.1 defines Li–Yorke chaos as the conclusion of Theorem A.1
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Theorem 4.3, p. 17 (PDF 19)

import Mathlib
import Definitions.hex_b0.hex_f6.Def_ChaosAutobid_Discrete
import Definitions.hex_de.hex_93.Def_ChaosAutobid_LiYorke

namespace ChaosAutobid

/-- **Theorem 4.3** (autobidding dynamics can exhibit Li–Yorke chaos) (arXiv:2602.09118v1, p. 17,
PDF 19): the infinite class of symmetric instances (9), one for every `v > 1`, with any learning rate
`η ≥ max{1, ln(3v − 1)/(v − 1)}`. For each of them the instance is symmetric; the diagonal is
invariant under (7), whose update at `(m, m)`, `m > 0`, is `(F(m), F(m))` with
`F(m) = m e^{η(v − m)}`; and `F` exhibits Li–Yorke chaos on `(0, ∞)` (the conclusion of Theorem A.1:
periodic points of every period and an uncountable scrambled set without periodic points). -/
theorem theorem_4_3 (v : ℝ) (hv : 1 < v) (η : ℝ)
    (hη : max 1 (Real.log (3 * v - 1) / (v - 1)) ≤ η) :
    (instance9 v hv).toSystem.IsSymmetric ∧
    (∀ m : ℝ, 0 < m →
      (instance9 v hv).toSystem.entropicStep η (fun _ => m) = fun _ => map9 v hv η m) ∧
    (∀ m : ℝ, 0 < m → map9 v hv η m = m * Real.exp (η * (v - m))) ∧
    LiYorkeChaotic (map9 v hv η) (Set.Ioi 0) := by sorry

end ChaosAutobid
