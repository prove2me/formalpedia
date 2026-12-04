-- Prove2me | Theorems.hex_ab.hex_1c.Thm_GlobalTheory_PeriodCoord_riemann_converse
-- name    : GlobalTheory.PeriodCoord.riemann_converse
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:32:34.319481+00:00
-- url     : https://prove2.me/theorems/ab1c90b5-26f5-5858-8230-f856e766e8ee
-- title:
--   Period Coord: riemann converse
-- statement:
--   The Period Coord construction uses the riemann converse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannRelationConverseConjAffine.lean#L54-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannRelationConverseConjAffine.lean#L54-L114

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_87.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannRelationConverseConjAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PELU
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm)
open GlobalTheory GlobalTheory.PeriodCoord

theorem GlobalTheory.PeriodCoord.riemann_converse {g : ℕ} (M₀ C : Matrix (Fin g) (Fin g) ℂ) (hH : M₀ᴴ = M₀) (_hdet : M₀.det ≠ 0)
    (hS : (Cᵀ * M₀)ᵀ = Cᵀ * M₀) (hY : (1 - C.map star * C).det ≠ 0) :
    (M₀ * (1 - C.map star * C)⁻¹)ᴴ = M₀ * (1 - C.map star * C)⁻¹ ∧
      ∀ z w : Fin g → ℂ, (hermForm (M₀ * (1 - C.map star * C)⁻¹) (z + C *ᵥ star z) (w + C *ᵥ star w)).im =
        (hermForm M₀ z w).im := by sorry
