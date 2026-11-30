-- Prove2me | Theorems.hex_65.hex_f8.Thm_GlobalTheory_CMTorsion_curve_map
-- name    : GlobalTheory.CMTorsion.curve_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:17:22.225149+00:00
-- url     : https://prove2.me/theorems/65f88184-d09c-59df-8240-6114ae910efc
-- title:
--   CMTorsion: curve map
-- statement:
--   The CMTorsion construction uses the curve map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnimodularSolCoords.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnimodularSolCoords.lean#L50-L52

import Mathlib
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnimodularSolCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.WeierstrassCurve (scheme ptHom IsUnimodularSol)
open GlobalTheory GlobalTheory.CMTorsion

theorem GlobalTheory.CMTorsion.curve_map {Λ₀ Λ₁ : PeriodPair} {Ω₀ Ω₁ : ℂ} (g : ℂ →+* ℂ) (h₂ : g (Λ₀.g₂ / Ω₀ ^ 4) = Λ₁.g₂ / Ω₁ ^ 4)
    (h₃ : g (Λ₀.g₃ / Ω₀ ^ 6) = Λ₁.g₃ / Ω₁ ^ 6) : (curve Λ₀ Ω₀).map g = curve Λ₁ Ω₁ := by sorry
