-- Prove2me | Theorems.hex_d3.hex_0b.Thm_GlobalTheory_HopfFourier_surjective_of_integral_sq_card
-- name    : GlobalTheory.HopfFourier.surjective_of_integral_sq_card
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:57:40.712857+00:00
-- url     : https://prove2.me/theorems/d30b195e-ee77-560d-adbf-f7b0b95f0dea
-- title:
--   Hopf Fourier: surjective of integral sq card
-- statement:
--   The Hopf Fourier construction uses the surjective of integral sq card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualIntegralCounit.lean#L16-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualIntegralCounit.lean#L16-L98

import Mathlib
import Definitions.hex_d1.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementCartierDualTraceStatement
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_1b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualIntegralCounit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HopfFourier

theorem GlobalTheory.HopfFourier.surjective_of_integral_sq_card : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (A : Type) [CommRing A] [HopfAlgebra R A] [IsCocomm R A] [Module.Finite R A] [Module.Projective R A] (f : CartierDual R A →ₐc[R] A) (Λ : CartierDual R A) (y : R), (∀ d : CartierDual R A, d * Λ = algebraMap R _ (Coalgebra.counit (R := R) d) * Λ) → Coalgebra.counit (R := R) Λ = y → algebraMap R K y ^ 2 = (Nat.card (A →ₐ[R] K) : K) → Function.Injective f → Function.Surjective f := by sorry
