-- Prove2me | Theorems.hex_8d.hex_aa.Thm_Auto_aux_prismForm_tensorSquareExtension_last_mono
-- name    : Auto.aux_prismForm_tensorSquareExtension_last_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:02:22.168216+00:00
-- url     : https://prove2.me/theorems/8daa0aa0-8006-518f-8b48-5409ae8560d5
-- title:
--   Auto: aux prism Form tensor Square Extension last mono
-- statement:
--   Monotonicity of a prism form after appending a terminal tensor-square factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L361-L399
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L361-L399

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

theorem Auto.aux_prismForm_tensorSquareExtension_last_mono
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (M N : MKernel k) (hM : MemW0 M) (hN : MemW0 N)
    (hM_nonneg : ∀ y, 0 ≤ M y) (hMN : ∀ y, M y ≤ N y)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    prismForm n (k + 1) (by omega) (by omega)
      (tensorSquareExtension (k + 1) (by omega) (Fin.last k) M phi) (fun a x => F a x) ≤
    prismForm n (k + 1) (by omega) (by omega)
      (tensorSquareExtension (k + 1) (by omega) (Fin.last k) N phi) (fun a x => F a x) := by sorry
