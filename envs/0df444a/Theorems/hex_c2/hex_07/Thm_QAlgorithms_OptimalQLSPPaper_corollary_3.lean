-- Prove2me | Theorems.hex_c2.hex_07.Thm_QAlgorithms_OptimalQLSPPaper_corollary_3
-- name    : QAlgorithms.OptimalQLSPPaper.corollary_3
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T23:06:20.511324+00:00
-- url     : https://prove2.me/theorems/c2075927-1f83-5727-bbcf-516e7f6969c9
-- title:
--   Corollary 3 — any $N\times N$ unitary with $O(\sqrt N\log(1/\epsilon))$ entry queries
-- statement:
--   For each public dimension $N>0$, exact entry encoding and tolerance $0<\epsilon<1/2$, there is a single circuit $W$ using at most $C\sqrt N\log(2/\epsilon)$ entry queries, for an absolute $C$. For every unitary $U$, every compatible entry oracle and every unit input $\psi$, the Euclidean distance between $W(|0^a\rangle\otimes\psi)$ and $|0^a\rangle\otimes U\psi$ is at most $\epsilon$.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, Corollary 3, §4.
--
--   **Proof uses.** Lemma 14 and robust oblivious amplitude amplification. A zero-ancilla block within $\delta$ of $U$ gives full-state error at most $\sqrt{2\delta}$. Choosing $\delta=\epsilon^2/2$ preserves the asymptotic query bound.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QAlgorithms.OptimalQLSPPaper

open QAlgorithms

theorem corollary_3 :
    ∃ C : ℝ, 0 < C ∧ ∀ (N b : ℕ) (decode : Qubits b → ℂ) (eps : ℝ), 0 < N → 0 < eps → eps < 1 / 2 →
      ∃ (a : ℕ) (c : FiniteOracleCircuit
          (fun _ : Fin 1 => Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) (fun _ => true)
          (Qubits a × Fin N)),
        (c.queryCount 0 : ℝ) ≤ C * Real.sqrt N * Real.log (2 / eps) ∧
        ∀ (U : Matrix (Fin N) (Fin N) ℂ)
          (O : (k : Fin 1) → Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b))
            (Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) ℂ),
          U ∈ Matrix.unitaryGroup (Fin N) ℂ → IsEntryOracle U decode (O 0) →
          ∀ ψ : EuclideanSpace ℂ (Fin N), IsState ψ →
            ‖act (c.unitary O) (tensorVec (zeroKet a) ψ) -
              tensorVec (zeroKet a) (act U ψ)‖ ≤ eps := by
  sorry

end QAlgorithms.OptimalQLSPPaper
