-- Prove2me | Theorems.hex_60.hex_dd.Thm_Auto_aux_rho_kernels_reduction
-- name    : Auto.aux_rho_kernels_reduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:44:17.575139+00:00
-- url     : https://prove2.me/theorems/60dd3dbf-dfef-5ea0-8efb-d1283413091c
-- title:
--   Auto: aux rho kernels reduction
-- statement:
--   The Auto construction uses the aux rho kernels reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L268-L449
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L268-L449

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_rho_kernels_reduction {n : ℕ} (hn : 2 ≤ n) (a : ℤ → ℝ)
    (ha : SpacedSequence a) (h : ℕ) (j : ℤ) :
    MemW0 (rhoKernel n a h j) ∧
      (∀ x p : ℝ, 1 ≤ h →
        |rhoKernel n a h j (x + p) - rhoKernel n a h j x| ≤
          C_rhoKernelsReduction * min 1 ((rhoUpperScale a h j)⁻¹ * |p|) *
            (scaledBracketBumpReal 2 (rhoUpperScale a h j) (x + p) +
              scaledBracketBumpReal 2 (rhoUpperScale a h j) x)) ∧
      ∀ x : ℝ, |rhoKernel n a h j x| ≤
        C_rhoKernelsReduction *
          (scaledBracketBumpReal 2 (rhoLowerScale a h j) x +
            scaledBracketBumpReal 2 (rhoUpperScale a h j) x) := by sorry
