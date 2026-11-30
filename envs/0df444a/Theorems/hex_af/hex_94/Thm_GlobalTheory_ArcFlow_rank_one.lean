-- Prove2me | Theorems.hex_af.hex_94.Thm_GlobalTheory_ArcFlow_rank_one
-- name    : GlobalTheory.ArcFlow.rank_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:13:21.169914+00:00
-- url     : https://prove2.me/theorems/af94fab9-cd98-551b-8277-f60552c8232a
-- title:
--   Arc Flow: rank one
-- statement:
--   The Arc Flow construction uses the rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/EqZeroOfTraceLattice.lean#L162-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/EqZeroOfTraceLattice.lean#L162-L308

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfTraceLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing GlobalTheory.ArcQ
open GlobalTheory GlobalTheory.ArcFlow
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r : ℕ} (X : Data E r)
variable {La Y : Type} [AddCommGroup La] [Module (𝓞 E) La] [AddCommGroup Y] [Module (𝓞 E) Y]
  (φ : La ≃ₗ[𝓞 E] X.Λ) (EF : LinearMap.BilinForm ℤ La)
  (iso : ∀ a b, ((EF a b : ℤ) : ℚ) = Algebra.trace ℚ E (-X.ξ0 * herm X.Gm (φ a : Fin r → E) (φ b)))
  (y : La →ₗ[𝓞 E] Y)
include iso

theorem GlobalTheory.ArcFlow.rank_one [Module.Finite ℤ Y] (hY : Module.finrank (𝓞 E) Y = 1) (hκ : X.κ0 = 2 * X.ξ0)
    (hy : Function.Surjective y) (be : LinearMap.BilinForm ℤ Y) (hsym : ∀ a b, be a b = be b a)
    (hpos : ∀ a, a ≠ 0 → 0 < be a a) (nn : La →ₗ[𝓞 E] La) (hnn : ∀ v v', -EF (nn v) v' = be (y v) (y v'))
    (hrep : ∀ η : Module.Dual ℤ Y, ∃ t, ∀ v, -EF t v = η (y v))
    (ξ : Module.Dual ℤ Y) (hξ : ξ ≠ 0) (t : La) (ht : ∀ v, -EF t v = ξ (y v)) (hyt : y t = 0) :
    ∃ sE : E, X.IsIso (φ t : Fin r → E) ∧ IsBePar ξ be sE ∧ (∀ τ : E →+* ℂ, 0 < (τ sE).re) ∧
      (∀ (N : ℕ) (s : E), LevelPar ξ N s → ∀ v ∈ X.Λ, ∃ u ∈ X.Λ,
        (transvMat X.Gm (φ t : Fin r → E) (s * X.κ0)).mulVec v - v = (N : E) • u) ∧
      ∀ v, (φ (nn v) : Fin r → E) =
        (-(sE * X.κ0 * herm X.Gm (φ v : Fin r → E) (φ t))) • (φ t : Fin r → E) := by sorry
