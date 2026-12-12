-- Prove2me | Theorems.hex_a4.hex_0a.Thm_HILL_PRG_false_entropy64_to_gen
-- name    : HILL.PRG.false_entropy64_to_gen
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:50:08.485634+00:00
-- url     : https://prove2.me/theorems/a40a25cf-bd2b-5356-a65a-62fa760c05e5
-- title:
--   The construction (6.8) gives a false-entropy generator
-- statement:
--   Let $f:\{0,1\}^n\to\{0,1\}^{\ell_n}$ be a P-time function ensemble, let $h$ and $h'$ be P-time keyed families with the lengths of (6.1)–(6.7) (input length $n$ and output length $n+\lceil\log_2(2n)\rceil$ for $h$; input length $k_n$ and output length $m_n$ for $h'$), and suppose the finite-seed version of construction (6.8) satisfies the conclusion of Theorem 6.2: it is computable in polynomial time with advice $m_n$, its output $\mathcal D$ is computationally indistinguishable from the law $\mathcal E$ obtained by replacing the $m_n$ hashed bits with uniform bits, and
--
--   $$
--   \mathbf H(\mathcal E)\ \ge\ \mathbf H(\mathcal D)+10n^2\qquad\text{for all large } n.
--   $$
--
--   Then there is a mildly nonuniform false-entropy generator in the sense of Definition 3.9: a P-time ensemble $g$ with polynomially bounded advice and a polynomial parameter $s_n$ such that some P-samplable ensemble indistinguishable from $g$ has Shannon entropy at least $\mathbf H(g)+s_n$.
--
--   The point of this lemma is that the seed of (6.8) contains indices $I'_j\in\{0,\dots,n-1\}$, which are not uniform bit strings; the lemma realizes the construction as a function ensemble on uniformly random bit strings with the same input and output lengths conventions as the rest of the paper, keeping an inverse-polynomial false-entropy gap.
--
--   **Formalization Note** The hypothesis is the model's `IsFalseEntropy64`, the conclusion of the formalized Theorem 6.2 (`HILL.PRG.theorem_6_2`); the conclusion is the model's `IsFalseEntropyGen` together with `PolyParam s`.
-- source:
--   Håstad, Impagliazzo, Levin, Luby, A Pseudorandom Generator from Any One-Way Function, SIAM J. Comput. 28(4), 1999, pp. 1385–1387, construction (6.1)–(6.8) and Theorem 6.2; Definition 3.9 (false-entropy generator, p. 1374); https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf

import Mathlib
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Definitions.hex_b6.hex_13.Def_HILL_PRG_Constructions

namespace HILL.PRG

/-- The Section 6 finite-seed construction yields a false-entropy generator on uniform
bit-string seeds. -/
theorem false_entropy64_to_gen (F : FunEns) (hf : ∀ n, F.t n = n)
    (hF : F.PTime (fun _ => 0)) (k : ℕ → ℕ) (h hp : HashFamily)
    (hh : h.PTime) (hhp : hp.PTime)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hpin : ∀ n, 1 ≤ n → hp.inLen n = k n)
    (hpout : ∀ n, 1 ≤ n → hp.outLen n = m64 F k n)
    (hFE : IsFalseEntropy64 F h hp k) :
    ∃ (G : FunEns) (a : ℕ → ℕ) (s : ℕ → ℝ), PolyParam s ∧ IsFalseEntropyGen G a s := by sorry

end HILL.PRG
