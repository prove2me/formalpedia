-- Prove2me | Theorems.hex_c3.hex_f7.Thm_QuantumLTF_Membership_Supplement_qht_compile_degree_filter
-- name    : QuantumLTF.Membership.Supplement.qht_compile_degree_filter
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T15:15:34.97369+00:00
-- url     : https://prove2.me/theorems/c3f7daea-1bb4-5271-9bb9-254aa0afaf6e
-- title:
--   Tag-preserving compiler for the Hermite degree filter
-- statement:
--   Given a tag-preserving proposal circuit, compose it with a degree filter using a fresh clock of width $q$. The circuit preserves the requested degree and adds at most $82q^3$ gates. On the clean output branch the composition applies a contraction to the proposal samples, and at each low-band Hermite vector that contraction is within the exponential phase-estimation error of the exact selected-degree output.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, Lemmas 20–23

import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives

theorem QuantumLTF.Membership.Supplement.qht_compile_degree_filter :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ q a : ℕ, 0 < q → ∀ A : Circuit gates12 (q+(q+a)), qhtPreservesTag A →
      ∃ P : Circuit gates12 (q+(q+(q+a))), P.size ≤ A.size+82*q^3 ∧ qhtPreservesTag P ∧
        ∀ k : ℕ, k < 2^q →
          ∃ T : EuclideanSpace ℂ (Qubits q) →L[ℂ] EuclideanSpace ℂ (Qubits q),
          (∀ v, ‖T v‖ ≤ ‖v‖) ∧ qhtGoodSamples P k = T (qhtGoodSamples A k) ∧
          ∀ j : ℕ, j < 2^q → (j:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) →
            ‖T (discreteHermiteKet q j) - (if j = k then discreteHermiteKet q k else 0)‖ ≤
              (q:ℝ)*B*Real.exp (-c*(2:ℝ)^q) := by sorry
