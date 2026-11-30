-- Prove2me | Theorems.hex_d5.hex_48.Thm_SYK_CLT_Rademacher_radE_const_mul
-- name    : SYK.CLT.Rademacher.radE_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:12.485193+00:00
-- url     : https://prove2.me/theorems/d54882e1-133c-5477-a282-f69f7b517668
-- title:
--   Rademacher: rad E const mul
-- statement:
--   The Rademacher construction uses the rad E const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/Rademacher.lean#L67-L70
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/Rademacher.lean#L67-L70

module
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SYK.GaussianChaos
open SYK SYK.CLT SYK.CLT.Rademacher

theorem SYK.CLT.Rademacher.radE_const_mul (N : ℕ) (a : ℝ) (f : (Fin N → Bool) → ℝ) :
    radE N (fun ε => a * f ε) = a * radE N f := by sorry
