-- Prove2me | Theorems.hex_51.hex_c9.Thm_UmegakiDPI_tendsto_tr_perturb
-- name    : UmegakiDPI.tendsto_tr_perturb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:50:47.08745+00:00
-- url     : https://prove2.me/theorems/51c96e53-9528-5c7f-ad1c-acc2c98a967b
-- title:
--   Umegaki DPI: tendsto tr perturb
-- statement:
--   `Re Tr(ρ + ε•1) → Re Tr ρ` as `ε → 0⁺`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L166-L181
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L166-L181

import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
set_option autoImplicit true
open UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem UmegakiDPI.tendsto_tr_perturb {ρ : B ℋ} :
    Filter.Tendsto (fun ε : ℝ =>
      (Tr ((ρ + (ε : ℂ) • 1 : B ℋ) : L ℋ)).re) (𝓝[>] (0:ℝ))
      (𝓝 (Tr (ρ : L ℋ)).re) := by sorry
