-- Prove2me | Theorems.hex_aa.hex_f8.Thm_ConstOverheadCompile_Main_Supplement_amplify_heralded_weighted
-- name    : ConstOverheadCompile.Main.Supplement.amplify_heralded_weighted
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-08T03:23:30.981925+00:00
-- url     : https://prove2.me/theorems/aaf89630-6248-5a80-ae65-6ddeb86492cc
-- title:
--   Constant-success heralded preparation to deterministic weighted preparation
-- statement:
--   For any fixed positive lower bound on success amplitude, an approximately prepared normalized weighted state on a binary label register and garbage can be extracted unitarily with error 2^-m. An extra constant number of precision bits is sufficient for the input approximation. The total gate count and output width are linear in the input circuit size, input width and precision, with the label register unchanged; normalized garbage may be enlarged. This is constant-round exact amplitude amplification with an approximated dilution rotation and clean zero reflections.
-- source:
--   Supporting theorem for Lemma 12 of Quantum circuit compilation with constant overhead, STOC 2027 submission #397, Appendix C.2.

import Mathlib
import Definitions.hex_c1.hex_43.Def_ConstOverheadCompile_Main_Supplement_LCU
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient

namespace ConstOverheadCompile.Main.Supplement
open QAlgorithms ConstOverheadCompile.Main in
theorem amplify_heralded_weighted :
    ∀ δ : ℝ, 0 < δ → ∃ (d : ℕ) (C : ℝ), 0 < C ∧
      ∀ (r K b a m : ℕ) (p : ℝ) (w : Fin (K+1) → ℂ)
        (g : Fin (K+1) → EuclideanSpace ℂ (Qubits b))
        (U : Circuit CliffordT ((r+b)+a)),
        1 ≤ m → δ ≤ p → p ≤ 1 →
        (∀ k, ‖g k‖ = 1) →
        let ψ := ∑ k : Fin (K+1), w k • kTensor r k (g k)
        ‖ψ‖ = 1 →
        ‖projZero (act U.unitary (zeroKet ((r+b)+a))) - (p:ℂ) • ψ‖ ≤ ((1:ℝ)/2)^(m+d) →
        ∃ (B' : ℕ) (V : Circuit CliffordT (r+B'))
          (g' : Fin (K+1) → EuclideanSpace ℂ (Qubits B')),
          (((r+B' : ℕ) : ℝ) ≤ C*((r+b+a:ℕ)+(U.size:ℝ)+m+d+1)) ∧
          (V.size : ℝ) ≤ C*((r+b+a:ℕ)+(U.size:ℝ)+m+d+1) ∧
          (∀ k, ‖g' k‖ = 1) ∧
          ‖act V.unitary (zeroKet (r+B')) - ∑ k : Fin (K+1), w k • kTensor r k (g' k)‖ ≤ ((1:ℝ)/2)^m := by sorry
end ConstOverheadCompile.Main.Supplement
