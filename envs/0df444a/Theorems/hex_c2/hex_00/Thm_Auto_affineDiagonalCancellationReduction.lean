-- Prove2me | Theorems.hex_c2.hex_00.Thm_Auto_affineDiagonalCancellationReduction
-- name    : Auto.affineDiagonalCancellationReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:30:56.792166+00:00
-- url     : https://prove2.me/theorems/c2008878-98c9-4cb2-b4ea-bd0cc7fdedcd
-- title:
--   Auto: affine Diagonal Cancellation Reduction
-- statement:
--   **Lemma (affine diagonal cancellation - reduction variant).**
--
--   Let $M\in W_0(\mathbb R^2)$ satisfy for every $\xi\in\mathbb R$
--
--   $$
--   \widehat M(\xi,-\xi)=0
--   $$
--
--    Then for every $x\in\mathbb R$,
--
--   $$
--       \int_{\mathbb R}M(x+q,q)\,dq=0
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L611-L663
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L611-L663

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

theorem Auto.affineDiagonalCancellationReduction (M : RealPlane → ℝ) (hM : MemW0 M)
    (hcancel : ∀ ξ : ℝ, aux_fourierPlane M (ξ, -ξ) = 0) (x : ℝ) :
    ∫ q : ℝ, M (x + q, q) = 0 := by sorry
