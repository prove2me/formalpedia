-- Prove2me | Theorems.hex_cf.hex_8d.Thm_GlobalTheory_SiegelSet_exists_cons
-- name    : GlobalTheory.SiegelSet.exists_cons
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:07:59.147511+00:00
-- url     : https://prove2.me/theorems/cf8d8130-1c52-508e-9e1a-991600bfe219
-- title:
--   Siegel Set: exists cons
-- statement:
--   The Siegel Set construction uses the exists cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsSmoothModerateOfIsAutFunSm.lean#L135-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsSmoothModerateOfIsAutFunSm.lean#L135-L158

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ENNReal ContDiff
open GlobalTheory GlobalTheory.SiegelSet
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}

theorem GlobalTheory.SiegelSet.exists_cons {E V : Type} [Field E] [CharZero E] [AddCommGroup V] [Module E V] {s : E →+* E}
    (B : V →ₛₗ[s] V →ₗ[E] E) (hs : ∀ u v, B u v = s (B v u)) {x y : Fin r → V} (hx : ∀ i j, B (x i) (x j) = 0)
    (hy : ∀ i j, B (y i) (y j) = 0) (hxy : ∀ i j, B (x i) (y j) = if i = j then 1 else 0) {z w₀ : V}
    (hxz : ∀ i, B (x i) z = 0) (hyz : ∀ i, B (y i) z = 0) (hzz : B z z = 0) (hw₀ : B z w₀ = 1) :
    ∃ x y : Fin (r + 1) → V, (∀ i j, B (x i) (x j) = 0) ∧ (∀ i j, B (y i) (y j) = 0) ∧
      ∀ i j, B (x i) (y j) = if i = j then 1 else 0 := by sorry
