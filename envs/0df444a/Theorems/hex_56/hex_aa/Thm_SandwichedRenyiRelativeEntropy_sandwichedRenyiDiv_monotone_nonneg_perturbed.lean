-- Prove2me | Theorems.hex_56.hex_aa.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDiv_monotone_nonneg_perturbed
-- name    : SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_monotone_nonneg_perturbed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:40:38.452598+00:00
-- url     : https://prove2.me/theorems/56aa9c78-7245-551c-886a-d8fa79bcd64d
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Renyi Div monotone nonneg perturbed
-- statement:
--   Perturbed monotonicity for non-negative states under a CPTP map.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/Monotonicity.lean#L322-L334
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/Monotonicity.lean#L322-L334

import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_monotone_nonneg_perturbed
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {α : ℝ} (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hΦI : Φ.toFun (1 : L ℋ) ∈ pdSetLM (ℋ := 𝒦))
    {ε : ℝ} (hε : 0 < ε) :
    sandwichedRenyiDiv α (Φ.toFun (ρ + (ε : ℂ) • 1) : L 𝒦)
        (Φ.toFun (σ + (ε : ℂ) • 1) : L 𝒦) ≤
      sandwichedRenyiDiv α (ρ + (ε : ℂ) • 1)
        (σ + (ε : ℂ) • 1) := by sorry
