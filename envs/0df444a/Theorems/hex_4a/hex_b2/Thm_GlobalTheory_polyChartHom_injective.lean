-- Prove2me | Theorems.hex_4a.hex_b2.Thm_GlobalTheory_polyChartHom_injective
-- name    : GlobalTheory.polyChartHom_injective
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:16:42.066707+00:00
-- url     : https://prove2.me/theorems/4ab2eb1d-db4a-4846-9e06-03de4ead44dd
-- title:
--   Global Theory: poly Chart Hom injective
-- statement:
--   The Global Theory construction uses the poly Chart Hom injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/PolyChartSmoothFractionLift.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/PolyChartSmoothFractionLift.lean#L20-L24

import Mathlib
import Definitions.hex_e1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PolyChartSmoothFractionLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MvPolynomial
variable {K F₀ : Type} (V : Type) [Field K] [Field F₀] [Algebra K F₀] (R₀ : Subalgebra K F₀)

theorem GlobalTheory.polyChartHom_injective : Function.Injective (polyChartHom V R₀) := by sorry
