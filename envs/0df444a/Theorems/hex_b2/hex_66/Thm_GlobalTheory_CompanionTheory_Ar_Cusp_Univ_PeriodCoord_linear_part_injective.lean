-- Prove2me | Theorems.hex_b2.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_PeriodCoord_linear_part_injective
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord.linear_part_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T17:30:45.151341+00:00
-- url     : https://prove2.me/theorems/b26644f4-a6a4-5f67-9783-7f51dc089974
-- title:
--   Period Coord: linear part injective
-- statement:
--   The Period Coord construction uses the linear part injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelNormalFormOfHermitian.lean#L173-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelNormalFormOfHermitian.lean#L173-L200

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_57.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelNormalFormOfHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Univ GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord
variable {I : Type} [Fintype I] [DecidableEq I]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord.linear_part_injective (L : (I → ℂ) →ₗ[ℝ] (I → ℂ)) (H M D : Matrix I I ℂ)
    (hpos : ∀ z : I → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ H *ᵥ star z).re)
    (hform : ∀ z w : I → ℂ, (L z ⬝ᵥ H *ᵥ star (L w)).im = (z ⬝ᵥ star w).im)
    (hL : ∀ z, L z = M *ᵥ z + D *ᵥ star z) : Function.Injective M.mulVec := by sorry
