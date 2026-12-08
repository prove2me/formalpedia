-- Prove2me | Theorems.hex_bd.hex_72.Thm_LinTimeQEC_proposition_5_1
-- name    : LinTimeQEC.proposition_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:41.879638+00:00
-- url     : https://prove2.me/theorems/bd72c0ca-7665-5288-8f1d-d5c2de776d3e
-- title:
--   Proposition 5.1 (p. 24): Algorithm 1 terminates and runs in linear time (corrected: stopping rule)
-- statement:
--   Fix degrees $\Delta_1,\Delta_2$ and a ratio $\rho$. There is $C$ such that for all $n,m$ with $n=\rho m$ and every Z-graph with these degrees: every run of the sequential error-reduction algorithm for X errors (Algorithm 1, stopping when the residual syndrome is zero or no bit qualifies) makes at most $m$ flips, in particular terminates; and some RAM procedure of cost (program length plus time budget) $\le C(n+m)$ maps every syndrome $\sigma_z$ to the output of a complete run of Algorithm 1 on $\sigma_z$.
--
--   Differences from the source:
--   - correction: Algorithm 1 loops `while σ̃ ≠ σ` (line 4) and flips a qualifying bit if there is one → the run stops when the residual syndrome is zero or no bit qualifies; reason: counterexample to the printed loop: a single check-bit error (Xz = e_ℓ) on any Z-graph with Δ1, Δ2 ≥ 2 — no bit qualifies, the residual syndrome stays nonzero, and the printed loop never terminates; the proof of Lemma 5.1 (p. 26) itself stops "when there is no message bit for the algorithm to flip". See DISPROOF.md
--   - generalization: "terminates" → every run makes at most m flips; reason: implies termination; the proof shows the syndrome weight (≤ m) drops at every flip
--   - generalization: codes built from lossless Z-graphs → every Z-graph with the degrees (Δ1, (n/m)Δ1, Δ2); no expansion assumed; reason: the proof uses only sparsity; lossless Z-graphs are a special case
--   - reading: "uses a linear number of classical gates" → a RAM procedure of cost ≤ C(n+m), C depending only on Δ1, Δ2 and ρ = n/m, outputting the result of some run; reason: the proof is a RAM argument ([SS96, Lemma 9]); Proposition 5.2 says "linear time"; a sequential loop is not a linear-size Boolean circuit
-- source:
--   arXiv:2603.04543v2, Proposition 5.1, p. 24

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_d8.hex_b4.Def_LinTimeQEC_Classical
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
import Definitions.hex_3e.hex_c4.Def_LinTimeQEC_Algorithms

set_option autoImplicit false

namespace LinTimeQEC

/-- **Proposition 5.1** (arXiv:2603.04543v2, p. 24; stopping rule corrected). The sequential
error-reduction algorithm for X errors (Algorithm 1, stopping when the residual syndrome is zero
or no bit qualifies) terminates — every run makes at most `m` flips — and uses a linear number
of classical operations: for fixed degrees `Δ1, Δ2` and ratio `ρ = n/m` there is `C` such that
for every Z-graph with these degrees a RAM procedure of cost (length plus time budget)
`≤ C (n + m)` maps every syndrome `σz` to the output of a run of Algorithm 1. -/
theorem proposition_5_1 (Δ1 Δ2 : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : ZGraph n m, G.HasDegrees Δ1 Δ2 →
      (∀ (σz : Fin m → ZMod 2) (k : ℕ) (s : ℕ → ZGraph.Alg1State n m), s 0 = (0, 0) →
          (∀ i < k, G.alg1Step σz (s i) (s (i + 1))) → k ≤ m) ∧
      ∃ P : RAMProc, (P.cost : ℝ) ≤ C * (n + m) ∧
        ∀ σz : Fin m → ZMod 2, ∃ out : Fin n → ZMod 2,
          P.eval (toBits σz) = some (toBits out) ∧ G.Alg1Output σz out := by sorry

end LinTimeQEC
