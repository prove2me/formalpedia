-- Prove2me | Theorems.hex_d1.hex_19.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_monotone
-- name    : SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:40:38.126164+00:00
-- url     : https://prove2.me/theorems/d119d567-76d0-542f-9029-0610ba4051ef
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Renyi Div NN monotone
-- statement:
--   **Theorem 1 (Frank–Lieb, arXiv:1306.5358v3): Data-processing for the
--       sandwiched Rényi relative entropy on non-negative operators.**
--
--       For any bundled CPTP map `Φ`, any
--       `α ∈ [1/2, 1) ∪ (1, ∞)`, and any
--       non-negative `ρ, σ : L ℋ`,
--
--         `D_α^{NN}(Φ ρ ‖ Φ σ) ≤ D_α^{NN}(ρ ‖ σ)`,
--
--       where `D_α^{NN}` is the Frank–Lieb extension (`sandwichedRenyiDivNN`) with
--       value `+∞ : EReal` on the support-mismatch region for `α > 1`.
--
--       This declaration covers the real range `α ∈ [1/2, 1) ∪ (1, ∞)` of the
--       paper's `1/2 ≤ α ≤ ∞`: the endpoint `α = ∞` is handled by the separate
--       declaration `maxRelEntropyNN_monotone`, and the endpoint `α = 1` (the
--       relative-entropy limit) is not formalized in this declaration. The
--       `ρ = 0` case (both sides equal to the convention value `0`) is a
--       Lean-side extension beyond the scope of Theorem 1 of the paper.
--
--   Source: this paper, arXiv:2607.05492v1, formalization of the main results in §4 (no individual paper
--   theorem number is assigned).
--   Source: arXiv:1306.5358v3, Theorem 1.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/Monotonicity.lean#L1135-L1211
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/Monotonicity.lean#L1135-L1211

import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_monotone
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦) {α : ℝ}
    (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    sandwichedRenyiDivNN α (Φ.toFun ρ)
      (Φ.toFun σ) ≤ sandwichedRenyiDivNN α ρ σ := by sorry
