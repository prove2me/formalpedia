-- Prove2me | Theorems.hex_90.hex_93.Thm_OnlineSelfishLB_theorem_2
-- name    : OnlineSelfishLB.theorem_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:02:56.365561+00:00
-- url     : https://prove2.me/theorems/90936178-83c2-5730-a7a3-4e6fc6846de5
-- title:
--   Theorem 2: two-sided truthful polynomial-time mechanism for the ℓq norm with ratio O(m^{(1/q)(1−1/q)}(log m)^{1+1/q²}) (corrected: polynomial-time clause for rational q)
-- statement:
--   For every real $q\ge1$ there are a constant $C>0$, a randomized online mechanism $F_m$ for every number $m$ of related machines, and two programs of the log-cost rational RAM with constants $C_t,K$ such that: when $q$ is rational, the programs implement every $F_m$ in expected bit time $C_t(|\text{input}|+1)^K$ on positive rational reports; and (for every real $q\ge1$) for every $m\ge1$, $F_m$ is valid, machine-side truthful and job-side truthful in expectation, and for every positive speed vector and finite sequence of positive sizes, under truthful reports, $E\|C\|_q\le C\,m^{\frac1q(1-\frac1q)}(\log_2m+1)^{1+1/q^2}\cdot\mathrm{OPT}$ and $\|C\|_q$ is at most that bound with probability at least $1-1/m^2$.
--
--   Differences from the source:
--   - reading: ℓq norm minimization → every real q with 1 ≤ q < ∞; reason: q = 1 is covered by the paper (all jobs to the fastest machine, p. 17); q = ∞ is Theorem 1
--   - reading: O(·) in Section 5 → constants chosen after q and before the instance; reason: q is a fixed parameter of the ℓq objective; the brief's reading of O(·) (constant may depend on q)
--   - reading: 'there exists a mechanism' that is O(log m)-competitive → ∃ C > 0 and one family F m (a mechanism for every m) chosen before m; reason: O(·) is a constant independent of m and the instance; the mechanism takes m as input, so one family serves every m
--   - reading: O(log m) → C·(log₂ m + 1) with C chosen before m and the instance; reason: at m = 1 the literal O(log m) = 0 is false (one machine: objective = OPT > 0); for m ≥ 2, log₂ m ≤ log₂ m + 1 ≤ 2 log₂ m, so no instance with m ≥ 2 changes
--   - reading: 'with high probability' → with probability at least 1 − 1/m²; reason: the proof cites Lemma 14, which gives 1 − 1/m² (p. 29)
--   - reading: 'randomized polynomial (time) mechanism' (no machine model named) → IsPolyTimeImpl F Pa Pp Ct K: two programs of the published log-cost rational RAM BlottoFPTAS.Main.BitRAM implement every F m on positive rational reports (arrival: machine with law alloc and a fee with mean fee; payments with mean pay), halting a.s., expected bit cost ≤ Ct·(|input|+1)^K; reason: the paper fixes no machine; platform precedent TIESharp.Supplement.theorem_1_3; m is part of the input, as in the paper's running-time discussion (pp. 16–17)
--   - correction: the polynomial-time claim for every q (no machine model named) → the polynomial-time clause (IsPolyTimeImpl) for rational q only; truthfulness, validity and both competitive clauses for every real q ≥ 1; reason: the paper's running-time argument (pp. 16–17, 29) computes Algorithm 3's shares s̄_i^γ/∑ s̄^γ (γ = q/(q−1)) and its test ‖C_k‖_q > Λ exactly, which in a finite-bit model needs a finite description of q: for an uncomputable q the shares determine q, so Algorithm 3 is not computable, and exact comparison of the powers 2^{zγ} for other irrational q is not covered by the argument; for rational q all quantities lie in ℚ(2^{1/d}) and the argument applies (excluded: the time clause at irrational q)
--   - encoding: random fees Q_j and payments P_i → the expected fee / expected payment (JobFee, MachinePay); reason: agents are risk-neutral (footnote 6, p. 3): utilities depend only on expectations
--   - reading: job j's completion time F_j and unit processing time with speeds s_i → computed with the reported speeds b_i; reason: the job sees the reported speeds; they are the true speeds when machines are truthful, which is the two-sided setting
--   - reading: 'after knowing the current load of every machine at its arrival' → every history: every positive report history pre and every outcome history past, including histories of probability zero; reason: the paper quantifies over the current state; Lemma 18 says 'given any current makespan C_i^(j)'
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Theorem 2, p. 17

import Mathlib
import Definitions.hex_07.hex_25.Def_OnlineSelfishLB_Mechanism
import Definitions.hex_a1.hex_06.Def_OnlineSelfishLB_PolyTime

namespace OnlineSelfishLB

open BlottoFPTAS.Main.BitRAM

/-- **Theorem 2** (Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3,
Theorem 2, p. 17; Extended Result II, p. 3). For online two-sided selfish scheduling with ℓq norm
minimization, there exists a randomized polynomial time mechanism that is two-sided truthful and
yields a competitive ratio of `O(m^{(1/q)(1−1/q)} · (log m)^{1+1/q²})` both in expectation and with
high probability.

For every real `q ≥ 1` there are a constant `C > 0`, a randomized online mechanism `F m` for every
number `m` of related machines, two log-cost rational RAM programs and constants `Ct, K` such that,
when `q` is rational, the programs implement every `F m` in expected bit time
`Ct · (|input| + 1)^K` on positive rational reports, and (for every real `q ≥ 1`) for every `m ≥ 1`, `F m` is valid, machine-side and job-side truthful in expectation,
and for every positive speed vector and every finite sequence of positive sizes, under truthful
reports, the expected ℓq norm of the completion times is at most
`C · m^{(1/q)(1−1/q)} · (log₂ m + 1)^{1+1/q²} · OPT` and the ℓq norm is at most that bound with
probability at least `1 − 1/m²`.

**Formalization Note.**
* `q` is a fixed real parameter with `1 ≤ q < ∞`; `q = 1` is included (all jobs to the fastest
  machine, p. 17). `C`, the mechanisms, the programs and `Ct, K` may depend on `q`, not on `m` or
  the instance.
* `log m` is `log₂ m + 1` (the `m = 1` boundary); "with high probability" is `1 − 1/m²`
  (Lemma 14, which the proof cites, p. 29).
* Online-ness, truthfulness and the polynomial-time clause are as in Theorem 1
  (`OnlineAlg`, `MachineTruthful`, `JobTruthful`, `IsPolyTimeImpl` on `BlottoFPTAS.Main.BitRAM`).
* The polynomial-time clause is stated for rational `q`; truthfulness and both competitive clauses
  hold for every real `q ≥ 1`. The paper names no machine model; its running-time argument
  (pp. 16–17, 29: "each `x_ij` can be calculated in polynomial time") computes Algorithm 3's shares
  `s̄_i^γ / ∑ s̄^γ`, `γ = q/(q−1)`, and its test `‖C_k‖_q > Λ` exactly. In a finite-bit model this
  needs a finite description of `q`: for an uncomputable `q` these shares determine `q`, so
  Algorithm 3 is not computable at all, and for other irrational `q` exact comparison of the
  powers `2^{zγ}` is not covered by the argument. For rational `q` every quantity lies in
  `ℚ(2^{1/d})` (`d` the denominator of `γ`), where the argument applies. -/
theorem theorem_2 :
    ∀ q : ℝ, 1 ≤ q →
      ∃ C : ℝ, 0 < C ∧ ∃ (F : (m : ℕ) → Mechanism m) (Pa Pp : Program) (Ct K : ℕ),
        ((∃ r : ℚ, (r : ℝ) = q) → IsPolyTimeImpl F Pa Pp Ct K) ∧
        ∀ m : ℕ, 0 < m →
          IsValid (F m).alg ∧ MachineTruthful (F m).alg (F m).pay ∧
            JobTruthful (F m).alg (F m).fee ∧
            ∀ (n : ℕ) (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
              expObj (F m).alg s p (fun ω => lqNorm q (completion s p ω)) ≤
                  C * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) * (Real.logb 2 m + 1) ^ (1 + 1 / q ^ 2) *
                    optLq q s p ∧
                1 - 1 / (m : ℝ) ^ 2 ≤
                  probEvent (F m).alg s p (fun ω => lqNorm q (completion s p ω) ≤
                    C * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) *
                      (Real.logb 2 m + 1) ^ (1 + 1 / q ^ 2) * optLq q s p) := by sorry

end OnlineSelfishLB
