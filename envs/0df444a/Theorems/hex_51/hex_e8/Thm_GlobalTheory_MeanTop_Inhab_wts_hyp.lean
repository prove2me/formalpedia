-- Prove2me | Theorems.hex_51.hex_e8.Thm_GlobalTheory_MeanTop_Inhab_wts_hyp
-- name    : GlobalTheory.MeanTop.Inhab.wts_hyp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:46:36.91343+00:00
-- url     : https://prove2.me/theorems/51e8dd88-7267-545d-9ba3-f11c39e90188
-- title:
--   Inhab: wts hyp
-- statement:
--   The Inhab construction uses the wts hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L183-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L183-L269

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

theorem GlobalTheory.MeanTop.Inhab.wts_hyp (ι : Type) (N kc p T Dd c0 G V : ℕ) (b : ℝ) (h1 : 1 ≤ kc) (h2 : kc < p) (h3 : p < N) (h4 : N - p < p)
    (hT : 4 * Dd + 4 ≤ T) (hG1 : 4 * (c0 + 2 * N + T + Dd + 1) + 1 ≤ G) (hG2 : 24 * N * T + 1 ≤ G)
    (hG3 : (T + Dd + 2) * (T + Dd + 2 + 2 * N) ≤ G)
    (hV : 4 * ((2 * N + c0 + (T + Dd + 1) * G * N + N) + (T + Dd + 1) * G * N + c0 + 2 * N) + 20 * N * T ≤ V)
    (hb : (((T + Dd + 1) * G * N + (T + Dd + 1) * V + 6 * N + 2 * c0 : ℕ) : ℝ) ≤ 2 * b) :
    (wts ι N kc p T Dd c0 G V b).Hyp := by sorry
