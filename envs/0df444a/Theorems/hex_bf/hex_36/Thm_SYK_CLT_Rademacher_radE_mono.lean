-- Prove2me | Theorems.hex_bf.hex_36.Thm_SYK_CLT_Rademacher_radE_mono
-- name    : SYK.CLT.Rademacher.radE_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:14.587582+00:00
-- url     : https://prove2.me/theorems/bf36f9d7-1c71-55d5-97d0-6aa81d053237
-- title:
--   Rademacher: rad E mono
-- statement:
--   The Rademacher construction uses the rad E mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/Rademacher.lean#L61-L65
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/Rademacher.lean#L61-L65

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

theorem SYK.CLT.Rademacher.radE_mono (N : ℕ) {f g : (Fin N → Bool) → ℝ} (h : ∀ ε, f ε ≤ g ε) :
    radE N f ≤ radE N g := by sorry
