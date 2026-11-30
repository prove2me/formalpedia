-- Prove2me | Theorems.hex_9a.hex_cc.Thm_GlobalTheory_MeanTop_Inhab_twoFlag_isSlope
-- name    : GlobalTheory.MeanTop.Inhab.twoFlag_isSlope
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:46:34.808558+00:00
-- url     : https://prove2.me/theorems/9acc08da-d29c-5fb9-9201-222c578dc485
-- title:
--   Inhab: two Flag is Slope
-- statement:
--   The Inhab construction uses the two Flag is Slope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L539-L548
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L539-L548

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLimDeg
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField
noncomputable section
open GlobalTheory GlobalTheory.MeanTop GlobalTheory.MeanTop.Inhab
open Filter Topology

theorem GlobalTheory.MeanTop.Inhab.twoFlag_isSlope (D : D7) (N j : ℕ) (hj : 1 ≤ j) (hjN : j < N) (B : ℝ) (u : D.what₂.Tau → Fin N → ℝ) :
    GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.IsSlope (twoFlag D.what₂.Tau N j hj hjN) B u
      (fun c : Bool => (if c then 1 else 0) + (0 - ∑ τ, ∑ i, |u τ i|)) := by sorry
