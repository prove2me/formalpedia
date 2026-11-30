-- Prove2me | Theorems.hex_99.hex_af.Thm_Auto_positiveTerms
-- name    : Auto.positiveTerms
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:10:46.734883+00:00
-- url     : https://prove2.me/theorems/99af5662-6955-59d0-aa4c-3a1be348ab39
-- title:
--   Auto: positive Terms
-- statement:
--   **Proposition (positive terms).**
--
--   Let $\gamma=(k,u,a)\in \Gamma$. Let $X\in \mathcal{X}_k$ and assume for each $i\in [k)$ and  $j\in
--   \mathbb{Z}$ we have
--    $X_{i,j}(u,v)=f_{i,j}(u)f_{i,j}(v)$ for some real valued $f_{i,j}\in W_0(\mathbb{R})$.
--   Then for each $i\in [k)$, $j\in\mathbb{Z}$, and for all $\mathbf{F}\in {\mathfrak{F}}$,
--
--   $$
--       \Lambda_k(\mathbf{M}(\gamma,X,i)_j)(\mathbf{F})\ge 0.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1168-L1184
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1168-L1184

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

theorem Auto.positiveTerms {n : ℕ} (γ : GeometricParameters n)
    (X : DoubleSequence γ.k) (_hX : MemDoubleSequence γ.k X)
    (hfactor : ∀ i j, ∃ f : ℝ → ℝ, MemW0 f ∧
      ∀ u v, X i j (u, v) = f u * f v)
    (i : Fin γ.k) (j : ℤ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    0 ≤ prismForm n γ.k γ.one_le_k γ.k_le_n (sandwichKernel γ X i j)
      (fun a z => F a z) := by sorry
