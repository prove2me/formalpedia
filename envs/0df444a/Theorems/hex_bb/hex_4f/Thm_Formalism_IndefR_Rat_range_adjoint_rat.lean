-- Prove2me | Theorems.hex_bb.hex_4f.Thm_Formalism_IndefR_Rat_range_adjoint_rat
-- name    : Formalism.IndefR.Rat.range_adjoint_rat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:13:43.404777+00:00
-- url     : https://prove2.me/theorems/bb4f3478-52a6-58f5-8933-9b5aeefd73db
-- title:
--   Rat: range adjoint rat
-- statement:
--   The Rat construction uses the range adjoint rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RationalAdjoints/RangeAdjointRat.lean#L27-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RationalAdjoints/RangeAdjointRat.lean#L27-L105

import Mathlib
import Definitions.hex_5c.hex_e1.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
import Definitions.hex_55.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_CoordRat
import Definitions.hex_75.hex_d0.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RangeAdjointRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Rat
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Cx.CxData

theorem Formalism.IndefR.Rat.range_adjoint_rat {K : Type} [Field K] [StarRing K] (σ : K →+* ℂ) {F : Type} [AddCommGroup F] [Module K F]
    {FC : Type} [NormedAddCommGroup FC] [InnerProductSpace ℂ FC] [FiniteDimensional ℂ FC]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (jR : F →ₛₗ[σ] FC) (h : F →ₗ⋆[K] F →ₗ[K] K) {ι : Type} (bb : Basis ι K F)
    (hli : LinearIndependent ℂ fun k => jR (bb k)) (hsp : Submodule.span ℂ (Set.range fun k => jR (bb k)) = ⊤)
    (hiso : ∀ x y, ⟪jR x, jR y⟫_ℂ = σ (h x y)) (Θ : FC →ₗ[ℂ] E) {N : ℕ} (ψ : Fin N → Module.Dual ℂ E)
    (hψ : ∀ e, (∀ i, ψ i e = 0) → e = 0) (hr : ∀ i x, ψ i (Θ (jR x)) ∈ Set.range σ) :
    Submodule.span ℂ (jR '' ((LinearMap.range (LinearMap.adjoint Θ)).comap jR : Set F)) =
      LinearMap.range (LinearMap.adjoint Θ) := by sorry
