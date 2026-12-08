-- Prove2me | Theorems.hex_8d.hex_04.Thm_QNonlinSingle_lemma_S5
-- name    : QNonlinSingle.lemma_S5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:41.166338+00:00
-- url     : https://prove2.me/theorems/8d048787-2e1e-50f0-a387-647104743b89
-- title:
--   Lemma S5 — Var[M̂^U_k] = O(max{1/d, d^{k−1}/N_M^k}) + 3µ under a µ-approximate 2k-design
-- statement:
--   For every integer $k>1$ there is $C_k>0$ such that for every $d=2^n$, state $\rho$, $N_M$, $\mu\le1$ and $\mu$-approximate unitary $2k$-design, $\operatorname{Var}[\hat M^U_k]\le C_k\max\{1/d,\ d^{k-1}/N_M^k\}+3\mu$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - encoding: µ-approximate 2k-design (S8) → IsHaarProb μH ∧ IsApproxDesign μH ν (2k) µ; reason: Choi's theorem
--   - encoding: E and Var over U ∼ ℰ and the N_M Born-rule outcomes b_U → expect / var (Bochner integral of the bounded estimator) under cbneSetting ν ρ N_M, the joint law of (U, b_U); reason: the paper's E_U E_{b_U} is this joint expectation (Lemma S1 proof)
--   - reading: the first variance term = O(·) for a constant integer k independent of d → ∃ C > 0 depending only on the order, ∀ d = 2^n, ρ, N_M (and O): ≤ C · (·); reason: the O(·) constants in the proofs depend only on k; small d is absorbed into C
-- source:
--   arXiv:2605.09958v2, Lemma S5, SM p. 7 (PDF 17)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_c0.hex_20.Def_QNonlinSingle_Design
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S5, SM p. 7 (PDF 17): for `k > 1` and a `μ`-approximate unitary
`2k`-design with `μ ≤ 1`, `Var[M̂^U_k] = O(max{1/d, d^{k−1}/N_M^k}) + 3μ`. -/
theorem lemma_S5 (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n NM : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (μH ν : Measure (U (2 ^ n))) (mu : ℝ),
      IsDensity ρ → IsHaarProb μH → mu ≤ 1 → IsApproxDesign μH ν (2 * k) mu →
      var (cbneSetting ν ρ NM) (fun x => Mhat k x.2) ≤
        C * max (1 / (2 ^ n : ℝ)) ((2 ^ n : ℝ) ^ (k - 1) / (NM : ℝ) ^ k) + 3 * mu := by sorry

end QNonlinSingle
