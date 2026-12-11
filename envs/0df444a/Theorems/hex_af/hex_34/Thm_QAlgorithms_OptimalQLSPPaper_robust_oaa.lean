-- Prove2me | Theorems.hex_af.hex_34.Thm_QAlgorithms_OptimalQLSPPaper_robust_oaa
-- name    : QAlgorithms.OptimalQLSPPaper.robust_oaa
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T23:06:22.605196+00:00
-- url     : https://prove2.me/theorems/af34f423-710c-5367-b628-5e08f0ba88b9
-- title:
--   Robust oblivious amplitude amplification [BCK15, Lemma 6] (cited, general $\alpha$)
-- statement:
--   For each constant $\alpha\ge1$ there are $C$ and $q$ such that a fixed circuit with at most $q$ calls turns any $(\alpha,\eta)$ block encoding of a unitary $U$ into a $(1,C\eta)$ block encoding of $U$.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, §4, proof of Corollary 3.
--
--   **Differences from the source.** Stated for arbitrary constant subnormalization $\alpha$ (Corollary 3 needs $\alpha=20/3$, not the $\alpha=2$ of one-step OAA).
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QAlgorithms.OptimalQLSPPaper

open QAlgorithms

theorem robust_oaa (alpha : ℝ) (halpha : 1 ≤ alpha) :
    ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ a n : ℕ,
      ∃ (a' : ℕ) (c : FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits a' × Fin n)),
        c.queryCount 0 ≤ q ∧
        ∀ (U : Matrix (Fin n) (Fin n) ℂ)
          (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ) (eta : ℝ),
          U ∈ Matrix.unitaryGroup (Fin n) ℂ → 0 ≤ eta →
          IsBlockEncoding (zeroAnc a) (O 0) alpha eta U →
          IsBlockEncoding (zeroAnc a') (c.unitary O) 1 (C * eta) U := by
  sorry

end QAlgorithms.OptimalQLSPPaper
