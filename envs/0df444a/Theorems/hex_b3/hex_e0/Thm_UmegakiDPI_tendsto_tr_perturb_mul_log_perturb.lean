-- Prove2me | Theorems.hex_b3.hex_e0.Thm_UmegakiDPI_tendsto_tr_perturb_mul_log_perturb
-- name    : UmegakiDPI.tendsto_tr_perturb_mul_log_perturb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:51:14.354802+00:00
-- url     : https://prove2.me/theorems/b3e0c72e-499e-4472-8968-db22be91b503
-- title:
--   Umegaki DPI: tendsto tr perturb mul log perturb
-- statement:
--   Boundary continuity of the cross term `Re Tr((ρ+ε)·log(σ+ε)) → Re Tr(ρ·log σ)`
--       for nonneg `ρ, σ` with `supp ρ ⊆ supp σ` (finite at singular `σ` since `ρ` kills
--       `ker σ`, so the divergent `log ε` on `ker σ` enters only via `ε·log ε → 0`).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L65-L162
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L65-L162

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

theorem UmegakiDPI.tendsto_tr_perturb_mul_log_perturb {ρ σ : B ℋ}
    (hσ : 0 ≤ σ)
    (hsupp : SupportLE (ρ : L ℋ) (σ : L ℋ)) :
    Filter.Tendsto (fun ε : ℝ =>
      (Tr (((ρ + (ε : ℂ) • 1) *
        CFC.log (σ + (ε : ℂ) • 1) : B ℋ) : L ℋ)).re)
      (𝓝[>] (0:ℝ))
      (𝓝 ((Tr ((ρ * CFC.log σ : B ℋ) : L ℋ)).re)) := by sorry
