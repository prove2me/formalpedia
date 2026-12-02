-- Prove2me | Theorems.hex_9b.hex_36.Thm_UmegakiDPI_tendsto_tr_faithful_cross
-- name    : UmegakiDPI.tendsto_tr_faithful_cross
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:50:48.376504+00:00
-- url     : https://prove2.me/theorems/9b36093a-6175-53f8-8483-8bb572897b1f
-- title:
--   Umegaki DPI: tendsto tr faithful cross
-- statement:
--   The Umegaki DPI construction uses the tendsto tr faithful cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L331-L451
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L331-L451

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

theorem UmegakiDPI.tendsto_tr_faithful_cross {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    {A B : 𝒦 →L[ℂ] 𝒦} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hsupp : SupportLE (B : L 𝒦) (A : L 𝒦))
    {cA cB : ℝ} (hcA : 0 < cA) :
    Filter.Tendsto (fun lam : ℝ =>
        (Tr (((((1 - lam : ℝ) : ℂ) • B + ((lam * cB : ℝ) : ℂ) • 1) *
            CFC.log (((1 - lam : ℝ) : ℂ) • A +
              ((lam * cA : ℝ) : ℂ) • 1) : 𝒦 →L[ℂ] 𝒦) : L 𝒦)).re)
      (𝓝[>] (0:ℝ))
      (𝓝 ((Tr ((B * CFC.log A : 𝒦 →L[ℂ] 𝒦) : L 𝒦)).re)) := by sorry
