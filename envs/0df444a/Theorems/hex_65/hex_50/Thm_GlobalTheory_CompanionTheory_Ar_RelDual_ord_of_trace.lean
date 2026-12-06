-- Prove2me | Theorems.hex_65.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_RelDual_ord_of_trace
-- name    : GlobalTheory.CompanionTheory.Ar.RelDual.ord_of_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:40:34.98498+00:00
-- url     : https://prove2.me/theorems/6550e7a0-9786-55b2-b79b-dd028b735662
-- title:
--   Rel Dual: ord of trace
-- statement:
--   The Rel Dual construction uses the ord of trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualBasisTraceLogNorm.lean#L196-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualBasisTraceLogNorm.lean#L196-L225

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_7d.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealPadicGeneratorLogNormStatement
import Definitions.hex_c5.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCoordinate
import Definitions.hex_e1.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualBasisTraceLogNorm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RelDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.Ar.RelDual.ord_of_trace (H : Host E) (x : Kf H)
    (h1 : ∃ z : ℤ, Algebra.trace ℚ (Kf H) (x * (rtL H)⁻¹) = z)
    (h2 : ∃ z : ℤ, Algebra.trace ℚ (Kf H) (x * w0L H * (rtL H)⁻¹) = z) :
    ∃ c ∈ Ord H, (c : E) = x := by sorry
