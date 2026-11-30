-- Prove2me | Theorems.hex_be.hex_f0.Thm_ExactLearningSeparation678_quantumExact_lower_padding
-- name    : ExactLearningSeparation678.quantumExact_lower_padding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:37:58.356308+00:00
-- url     : https://prove2.me/theorems/bef05ace-38db-5f9b-8da1-439a4b141547
-- title:
--   Quantum exact learning lower bound $T\ge K\log|C|/n$ on padded finite domains
-- statement:
--   This is the Servedio–Gortler information-theoretic lower bound for quantum exact learning, transported from Boolean cubes to an arbitrary finite coordinate set by zero padding.
--
--   Let $\iota$ be a finite set and let $C$ be a concept class of functions $c:\iota\to\{0,1\}$ with $|C|\ge 2$. Let $n\ge 1$ with $|\iota|\le 2^n$. There is an absolute constant $K>0$ (chosen before $\iota$, $C$, $n$, the workspace and the learner) such that every $T$-query quantum exact learner for $C$ — a query algorithm with input-independent unitaries, any finite workspace, and the standard XOR membership oracle $|x,b\rangle\mapsto|x,b\oplus c(x)\rangle$, which outputs the target with probability at least $2/3$ for every $c\in C$ — satisfies
--
--   $$
--   T \;\ge\; K\,\frac{\log |C|}{n}.
--   $$
--
--   The statement is the form of [SG04, Theorem 3.7] used in the proof of Theorem 1.5 (p.28) of the source: there $\iota=X_t$ has $N_t=t^{14}+t^{13}$ points and one takes $n=\lceil\log_2 N_t\rceil$. The mission description lists the padding of $X_t$ into a Boolean cube, the preservation of class size, and the transport of learners as proof obligations.
--
--   **Formalization Note** Natural logarithms are used; the bound for the cube $\{0,1\}^n$ is the platform theorem `QAlgorithms.LearningSurvey.servedioGortler_quantum_lower`.
-- source:
--   Arunachalam–Gilani–Mande, Optimal Quantum-Classical Separations for Exact Learning, STOC 2027 submission #678, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/678.pdf, p.28 (proof of Theorem 1.5, citing [SG04, Theorem 3.7]); Servedio–Gortler, SIAM J. Comput. 33(5) 2004

import Definitions.hex_3c.hex_b3.Def_QAlgorithms_Defs_Learning

set_option autoImplicit false

namespace ExactLearningSeparation678

/-- Servedio–Gortler information lower bound transported to an arbitrary finite coordinate set
`ι` of size at most `2^n` (zero padding into `{0,1}^n`). -/
theorem quantumExact_lower_padding :
    ∃ K : ℝ, 0 < K ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Finset (ι → Bool)),
      2 ≤ C.card → ∀ n : ℕ, 1 ≤ n → Fintype.card ι ≤ 2 ^ n →
      ∀ (w T : ℕ) (A : QAlgorithms.QueryAlg ι Bool (Fin w) T)
        (out : (ι × Bool) × Fin w → (ι → Bool)),
        QAlgorithms.Learning.IsQExactLearner A out C →
          K * Real.log (C.card : ℝ) / (n : ℝ) ≤ (T : ℝ) := by sorry

end ExactLearningSeparation678
