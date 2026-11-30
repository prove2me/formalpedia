-- Prove2me | Theorems.hex_8b.hex_f0.Thm_Auto_thetaPrimitive
-- name    : Auto.thetaPrimitive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:05:05.129974+00:00
-- url     : https://prove2.me/theorems/8bf07553-a864-5d2d-98bd-461a2c68ffa7
-- title:
--   Auto: theta Primitive
-- statement:
--   **Lemma.**
--
--   Let $\widetilde\theta$ be the primitive of $\theta$ fixed above. Then
--
--   $$
--   \operatorname{supp}(\widehat{\widetilde\theta})
--   \subset[-1,-2^{-2}]\cup[2^{-2},1]
--   \subset\operatorname{Ann}_1(1,2^2),
--   $$
--
--   $$
--   \operatorname{supp}(\widehat{T\widetilde\theta})
--   \subset[-1,-2^{-2}]\cup[2^{-2},1]
--   \subset\operatorname{Ann}_1(1,2^2).
--   $$
--
--   For $2\le N<N_{\text{Universal pair}}$,
--
--   $$
--   |\widetilde\theta(u)|
--   \le C_{\text{lem:theta\_prim},N}\langle u\rangle^N,
--   $$
--
--   $$
--   |T\widetilde\theta(u)|
--   \le C_{\text{lem:theta\_prim},N}\langle u\rangle^N,
--   $$
--
--   where
--
--   $$
--   C_{\text{lem:theta\_prim},N}
--   =2^{5N+6}C_{\text{Universal pair}}.
--   $$
--
--   See also `Auto.uniPair`,
--   `Auto.thetaPrimitive`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4333-L4351
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4333-L4351

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.thetaPrimitive (b : windowBasedBumpFunctions) (N : ℕ)
    (hN_two : 2 ≤ N) (hN_uni : N < N_uniPair) :
    (Function.support (FourierTransform.fourier
      (fun x : ℝ ↦ (windowBasedBumpFunctions.thetaTilde b x : ℂ))) ⊆ aux_frequencyAnnulus ∧
      aux_frequencyAnnulus ⊆ aux_sd_annulusOne 1 ((2 : ℝ) ^ 2)) ∧
    (Function.support (FourierTransform.fourier
      (fun x : ℝ ↦ (aux_sd_T (windowBasedBumpFunctions.thetaTilde b) x : ℂ))) ⊆
        aux_frequencyAnnulus ∧
      aux_frequencyAnnulus ⊆ aux_sd_annulusOne 1 ((2 : ℝ) ^ 2)) ∧
    (∀ u : ℝ, |windowBasedBumpFunctions.thetaTilde b u| ≤
      C_thetaPrimitive N * bracketBump u ^ N) ∧
    ∀ u : ℝ, |aux_sd_T (windowBasedBumpFunctions.thetaTilde b) u| ≤
      C_thetaPrimitive N * bracketBump u ^ N := by sorry
