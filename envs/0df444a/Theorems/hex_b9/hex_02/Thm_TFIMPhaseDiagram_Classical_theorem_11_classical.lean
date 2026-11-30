-- Prove2me | Theorems.hex_b9.hex_02.Thm_TFIMPhaseDiagram_Classical_theorem_11_classical
-- name    : TFIMPhaseDiagram.Classical.theorem_11_classical
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:48:01.478656+00:00
-- url     : https://prove2.me/theorems/b9029e45-0f07-4d9e-ad3a-a9d325f59226
-- title:
--   Theorem 11 (algorithmic core): classical estimation of Trotterized targets
-- statement:
--   Let $n\ge1$, let $J$ be symmetric, let $h,\eta\in\mathbb R^n$ be arbitrary signed fields with $\Delta(J)\alpha(\eta_{\min})\le1$, and let $\epsilon,\delta\in(0,1)$. There is one uniform admissible randomized Real-RAM program $P$, together with uniform constants $C,d$, with the following property. For every query $q$ (the partition function, a subset $S$, or a Pauli string $O$) there is a Trotter mesh $M\ge3$ satisfying
--
--   1. the mesh condition of Proposition 9 at accuracy $\epsilon/4$ for the fields $|\eta|$;
--   2. the mesh condition of Proposition 10 at accuracy $\epsilon/2$.
--
--   On the encoded input $(n,\epsilon,\delta,J,h,\eta,q)$, the program halts within the budget $C\lceil(1+n+\max|J|+\max|h|+\max|\eta|+\epsilon^{-1})^d\rceil(1+\lceil\log(1/\delta)\rceil)$. Its output is measurable, and with probability at least $1-\delta$ it approximates the Trotterized target of $q$, namely $\operatorname{Tr}(Q_M)$, $\operatorname{Tr}(X_SQ_M)/\operatorname{Tr}(Q_M)$ or $\operatorname{Tr}(OQ_M)/\operatorname{Tr}(Q_M)$. The approximation is multiplicative within $e^{\pm\epsilon/2}$ for the first two queries and additive within $\epsilon/2$ for Pauli strings.
--
--   This is the classical algorithmic core of Theorem 11. It uses Theorem 12 for the classical sampling and counting, Proposition 8 to rewrite traces as classical expectations, and the sign conjugation that makes all transverse fields nonnegative. Together with `theorem_11_trotter` it implies Theorem 11.
-- source:
--   Thuy-Duong (June) Vuong, A computational phase diagram for the transverse field Ising model, STOC 2027 submission #739 (October 2026), canonical source.pdf SHA256 02138c3ee0da2e11c9830e41e823dc009b55592cecb60f77602c2a404f2ecfc7, printed pp.9–10 = PDF pp.9–10, proof of Theorem 11 (estimation of Tr(X_S Q_M), Tr(Q_M) and of the Pauli ratio via Theorem 12)

import Definitions.hex_fc.hex_0a.Def_TFIMPhaseDiagram_Classical_traceSetup
import Definitions.hex_2c.hex_d1.Def_TFIMPhaseDiagram_Classical_trotterTarget

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical
/-- Theorem 11 proof, p.10: the classical estimation program for the Trotterized quantities. -/
theorem theorem_11_classical :
  ∃ (P : RAMProgram) (C d : ℕ), Admissible P ∧ 0 < C ∧
    ∀ (n : ℕ), 0 < n → ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ (h η : Fin n → ℝ), spectralWidth J * alpha (minField η) ≤ 1 →
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    ∀ q : Query n,
      ∃ M : ℕ, 3 ≤ M ∧
        (M : ℝ) ≥ trotterConstant J h * ((trotterConstant J h + 1) * n + 2 * ∑ i, |η i|) / (ε / 4) ∧
        (M : ℝ) ≥ 15 * max ((n : ℝ) * (rowNorm J + maxField h + maxField η) / (ε / 2))
          (Real.sqrt (((n : ℝ) * (rowNorm J + maxField h + maxField η)) ^ 3 / (ε / 2))) ∧
        let input := encodeInput J h η ε δ q
        let budget := goalBudget C d J h η ε δ
        let output := ramOutput P input budget
        HaltsWithin P input budget ∧ Measurable output ∧
          1 - δ ≤ MatMulTimeLP.tapeLaw.real {ω | GoodOutput (ε / 2) q (output ω) (trotterTarget J h η M q)} := by sorry
end TFIMPhaseDiagram.Classical
