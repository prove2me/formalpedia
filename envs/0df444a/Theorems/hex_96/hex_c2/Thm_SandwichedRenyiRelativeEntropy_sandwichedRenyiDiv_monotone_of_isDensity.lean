-- Prove2me | Theorems.hex_96.hex_c2.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDiv_monotone_of_isDensity
-- name    : SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_monotone_of_isDensity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:41:09.260414+00:00
-- url     : https://prove2.me/theorems/96c2ae02-9c66-5bab-8489-7b4c488a51fc
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Renyi Div monotone of is Density
-- statement:
--   The real-valued PD analytic core recovered from the Theorem 1 wrapper.
--   Source: arXiv:2607.05492v1, main.tex:1656–1683. Unlike the NN wrapper,
--   this corollary explicitly assumes PD inputs and outputs.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Theorem1.lean#L58-L72
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Theorem1.lean#L58-L72

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
import Definitions.hex_2f.hex_7f.Def_Quantum_QuantumEntropy_SandwichedRenyi_Theorem1
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel
universe u

theorem SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_monotone_of_isDensity
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦) {α : ℝ}
    (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hρpd : ρ ∈ pdSetLM (ℋ := ℋ)) (hσpd : σ ∈ pdSetLM (ℋ := ℋ))
    (hΦρpd : Φ.toFun ρ ∈ pdSetLM (ℋ := 𝒦))
    (hΦσpd : Φ.toFun σ ∈ pdSetLM (ℋ := 𝒦)) :
    sandwichedRenyiDiv α (Φ.toFun ρ) (Φ.toFun σ) ≤ sandwichedRenyiDiv α ρ σ := by sorry
