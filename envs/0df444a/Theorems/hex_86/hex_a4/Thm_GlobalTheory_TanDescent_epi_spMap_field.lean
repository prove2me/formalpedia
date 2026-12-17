-- Prove2me | Theorems.hex_86.hex_a4.Thm_GlobalTheory_TanDescent_epi_spMap_field
-- name    : GlobalTheory.TanDescent.epi_spMap_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:34:46.482002+00:00
-- url     : https://prove2.me/theorems/86a42fa1-ea06-5847-8b04-0186b0c793c8
-- title:
--   Tan Descent: epi sp Map field
-- statement:
--   The Tan Descent construction uses the epi sp Map field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorsChartIndependence.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorsChartIndependence.lean#L74-L80

import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_f3.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsChartIndependence
import Theorems.hex_46.hex_d3.Thm_GlobalTheory_Frames_ComplexTransfer_epi_spMap_field

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ShFam.Pad AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TanDescent

theorem GlobalTheory.TanDescent.epi_spMap_field {K L : Type} [Field K] [Field L] (f : K →+* L) : Epi (spMap f) := by sorry
