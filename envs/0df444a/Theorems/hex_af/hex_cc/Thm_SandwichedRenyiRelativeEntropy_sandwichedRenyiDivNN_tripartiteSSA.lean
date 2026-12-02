-- Prove2me | Theorems.hex_af.hex_cc.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_tripartiteSSA
-- name    : SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_tripartiteSSA
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:40.530216+00:00
-- url     : https://prove2.me/theorems/afccd135-0d69-5b4a-b279-c4b3fcfaae67
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Renyi Div NN tripartite SSA
-- statement:
--   The SSA-type Rényi inequality for every nonnegative tripartite operator.
--   Source: main.tex:204–218, Eq. intro-generalized-ssa; Frank–Lieb (2013), Thm. 1.
--   The density condition Tr ρ = 1 is unnecessary for this stronger NN statement.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/TripartiteSSA.lean#L110-L133
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/TripartiteSSA.lean#L110-L133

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

theorem SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_tripartiteSSA {α : ℝ} (hα : (1 : ℝ) / 2 ≤ α) (hα1 : α ≠ 1)
    (ρ : L (A ⊗[ℂ] (B ⊗[ℂ] C))) (hρ : 0 ≤ ρ) :
    let τ : L C := (((Module.finrank ℂ C : ℝ)⁻¹ : ℝ) : ℂ) • 1
    sandwichedRenyiDivNN α (traceOutLeft ρ)
      (TensorProduct.map (traceOutRight (traceOutLeft ρ)) τ) ≤
      sandwichedRenyiDivNN α ρ (tripartiteReference (traceOutThird ρ) τ) := by sorry
