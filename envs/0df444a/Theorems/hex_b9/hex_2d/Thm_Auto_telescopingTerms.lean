-- Prove2me | Theorems.hex_b9.hex_2d.Thm_Auto_telescopingTerms
-- name    : Auto.telescopingTerms
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:17:47.255965+00:00
-- url     : https://prove2.me/theorems/b92d3355-6ae2-57ba-92e9-da438f67d563
-- title:
--   Auto: telescoping Terms
-- statement:
--   **Proposition (telescoping terms).**
--
--   Let $\gamma=(k,u,a)\in \Gamma$.
--   Then $Y_\gamma\in \mathcal{X}_k$ and
--
--   $$
--       \|\sum_{i\in [k)} \mathbf{M}(\gamma,Y_\gamma,i)\|_{{\rm M}(k)}\le 2.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1417-L1428
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1417-L1428

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.telescopingTerms {n : ℕ} (γ : GeometricParameters n) :
    MemDoubleSequence γ.k (gaussianDifference γ) ∧
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
        (fun j => ∑ i, sandwichKernel γ (gaussianDifference γ) i j) ≤ 2 := by sorry
