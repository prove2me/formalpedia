-- Prove2me | Theorems.hex_70.hex_ed.Thm_LinTimeQEC_proposition_5_2
-- name    : LinTimeQEC.proposition_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:39.485773+00:00
-- url     : https://prove2.me/theorems/70edf85f-bcee-5ed0-ba77-5c0c3d8c6d52
-- title:
--   Proposition 5.2 (p. 27): Algorithm 2 terminates and runs in linear time (corrected: stopping rule)
-- statement:
--   Fix degrees $\Delta_1,\Delta_2$ and a ratio $\rho$. There is $C$ such that for all $n,m$ with $n=\rho m$ and every Z-graph with these degrees: every run of the sequential error-reduction algorithm for Z errors (Algorithm 2, stopping when the residual syndrome is zero or no bit qualifies) makes at most $m$ flips, in particular terminates; and some RAM procedure of cost $\le C(n+m)$ maps every syndrome $\sigma_x$ to the output of a complete run of Algorithm 2 on $\sigma_x$.
--
--   Differences from the source:
--   - correction: Algorithm 2 loops `while σ̃ ≠ σ` (line 4) and flips a qualifying bit if there is one → the run stops when the residual syndrome is zero or no bit qualifies; reason: counterexample to the printed loop: a single check-bit error (Xz = e_ℓ) on any Z-graph with Δ1, Δ2 ≥ 2 — no bit qualifies, the residual syndrome stays nonzero, and the printed loop never terminates; the proof of Lemma 5.1 (p. 26) itself stops "when there is no message bit for the algorithm to flip". See DISPROOF.md
--   - generalization: "terminates" → every run makes at most m flips; reason: implies termination; the residual syndrome weight (≤ m) drops at every flip
--   - generalization: codes built from lossless Z-graphs → every Z-graph with the degrees; no expansion assumed; reason: the argument uses only sparsity
--   - reading: "runs in linear time" → a RAM procedure of cost ≤ C(n+m), C depending only on Δ1, Δ2 and ρ, outputting the result of some run; reason: unit-cost RAM is the sequential model of the paper (p. 1, [SS96, Lemma 9])
-- source:
--   arXiv:2603.04543v2, Proposition 5.2, p. 27

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_d8.hex_b4.Def_LinTimeQEC_Classical
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
import Definitions.hex_3e.hex_c4.Def_LinTimeQEC_Algorithms

set_option autoImplicit false

namespace LinTimeQEC

/-- **Proposition 5.2** (arXiv:2603.04543v2, p. 27; stopping rule corrected). The sequential
error-reduction algorithm for Z errors (Algorithm 2, stopping when the residual syndrome is zero
or no bit qualifies) terminates — every run makes at most `m` flips — and runs in linear time:
for fixed degrees and ratio `ρ = n/m` there is `C` such that for every Z-graph with these
degrees a RAM procedure of cost `≤ C (n + m)` maps every syndrome `σx` to the output of a run of
Algorithm 2. -/
theorem proposition_5_2 (Δ1 Δ2 : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : ZGraph n m, G.HasDegrees Δ1 Δ2 →
      (∀ (σx : Fin m → ZMod 2) (k : ℕ) (s : ℕ → ZGraph.Alg2State n m), s 0 = (0, 0) →
          (∀ i < k, G.alg2Step σx (s i) (s (i + 1))) → k ≤ m) ∧
      ∃ P : RAMProc, (P.cost : ℝ) ≤ C * (n + m) ∧
        ∀ σx : Fin m → ZMod 2, ∃ out : Fin n → ZMod 2,
          P.eval (toBits σx) = some (toBits out) ∧ G.Alg2Output σx out := by sorry

end LinTimeQEC
