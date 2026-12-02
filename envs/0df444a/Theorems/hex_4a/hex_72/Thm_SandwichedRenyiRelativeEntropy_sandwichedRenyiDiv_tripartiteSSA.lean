-- Prove2me | Theorems.hex_4a.hex_72.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDiv_tripartiteSSA
-- name    : SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_tripartiteSSA
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:44.82564+00:00
-- url     : https://prove2.me/theorems/4a725e88-0d50-504e-95b1-ccc90e5d2a44
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Renyi Div tripartite SSA
-- statement:
--   The real-valued SSA-type inequality on its finite, nonzero domain.
--   Source: main.tex:204–218; Frank–Lieb (2013), Theorem 1, finite branch.
--   The trace hypotheses state the mathematical domain of the logarithmic formula;
--   the comparison itself needs only support inclusion and the two nonzero Q values.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/TripartiteSSA.lean#L139-L163
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/TripartiteSSA.lean#L139-L163

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Definitions.hex_10.hex_98.Def_Quantum_QuantumEntropy_SandwichedRenyi_TripartiteSSA
set_option autoImplicit true
open QuantumState QuantumChannel VonNeumann TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder
open SandwichedRenyiRelativeEntropy
universe u
variable {A B C : Type u} [Qudit A] [Qudit B] [Qudit C]
variable [Nontrivial A] [Nontrivial B] [Nontrivial C]

theorem SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_tripartiteSSA {α : ℝ}
    (hα : (1 : ℝ) / 2 ≤ α) (hα1 : α ≠ 1)
    (ρ : L (A ⊗[ℂ] (B ⊗[ℂ] C))) (hρ : 0 ≤ ρ)
    (hσ : tripartiteReference (traceOutThird ρ)
      ((((Module.finrank ℂ C : ℝ)⁻¹ : ℝ) : ℂ) • (1 : L C)) ∈ pdSetLM)
    (hQ : (sandwichedQuasi α ρ (tripartiteReference (traceOutThird ρ)
      ((((Module.finrank ℂ C : ℝ)⁻¹ : ℝ) : ℂ) • (1 : L C)))).re ≠ 0)
    (hQBC : (sandwichedQuasi α (traceOutLeft ρ)
      (TensorProduct.map (traceOutRight (traceOutLeft ρ))
        ((((Module.finrank ℂ C : ℝ)⁻¹ : ℝ) : ℂ) • (1 : L C)))).re ≠ 0)
    (_hTr : (Tr ρ).re ≠ 0) (_hTrBC : (Tr (traceOutLeft ρ)).re ≠ 0) :
    let τ : L C := (((Module.finrank ℂ C : ℝ)⁻¹ : ℝ) : ℂ) • 1
    sandwichedRenyiDiv α (traceOutLeft ρ)
      (TensorProduct.map (traceOutRight (traceOutLeft ρ)) τ) ≤
      sandwichedRenyiDiv α ρ (tripartiteReference (traceOutThird ρ) τ) := by sorry
