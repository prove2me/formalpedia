-- Prove2me | Theorems.hex_53.hex_c3.Thm_GlobalTheory_dimH_image_le_of_differentiableOn_complex
-- name    : GlobalTheory.dimH_image_le_of_differentiableOn_complex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:17:21.261003+00:00
-- url     : https://prove2.me/theorems/53c3e41c-6462-5057-8c30-2066a9707c68
-- title:
--   Global Theory: dim H image le of differentiable On complex
-- statement:
--   The Global Theory construction uses the dim H image le of differentiable On complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfCountableHolomorphicImagesCover.lean#L9-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfCountableHolomorphicImagesCover.lean#L9-L53

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_c7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfCountableHolomorphicImagesCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.dimH_image_le_of_differentiableOn_complex {d d' : ℕ} {U : Set (Fin d → ℂ)}
    {f : (Fin d → ℂ) → (Fin d' → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    dimH (f '' U) ≤ (Module.finrank ℝ (Fin d → ℂ) : ENNReal) := by sorry
