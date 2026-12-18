-- Prove2me | Theorems.hex_49.hex_5a.Thm_GlobalTheory_FourierInv_integral_eq_sum
-- name    : GlobalTheory.FourierInv.integral_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:34:58.544707+00:00
-- url     : https://prove2.me/theorems/495a200b-fd4c-5480-a846-d50e1f1bd8f2
-- title:
--   Fourier Inv: integral eq sum
-- statement:
--   The Fourier Inv construction uses the integral eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralElementCartierDualTrace.lean#L80-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralElementCartierDualTrace.lean#L80-L133

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_06.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparate
import Definitions.hex_85.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementCartierDualTrace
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
open GlobalTheory GlobalTheory.FourierInv

theorem GlobalTheory.FourierInv.integral_eq_sum : ∀ (K : Type) [Field K] [CharZero K] (H : Type) [CommRing H] [HopfAlgebra K H] [IsCocomm K H] [FiniteDimensional K H] [Fintype (H →ₐ[K] K)] [DecidableEq (H →ₐ[K] K)] (e : (H →ₐ[K] K) → H), (∀ m n : H →ₐ[K] K, n (e m) = if n = m then 1 else 0) → (∀ a : H, (∀ m : H →ₐ[K] K, m a = 0) → a = 0) → ∀ (Λ : CartierDual K H) (y : K), (∀ d : CartierDual K H, d * Λ = algebraMap K _ (Coalgebra.counit (R := K) d) * Λ) → Coalgebra.counit (R := K) Λ = y → y ^ 2 = (Fintype.card (H →ₐ[K] K) : K) → ∃ c : K, c ^ 2 * (Fintype.card (H →ₐ[K] K) : K) = 1 ∧ ∀ h : H, Λ h = c * ∑ m : H →ₐ[K] K, m h := by sorry
