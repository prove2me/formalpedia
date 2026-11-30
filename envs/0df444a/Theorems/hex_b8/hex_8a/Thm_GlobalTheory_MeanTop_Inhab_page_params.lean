-- Prove2me | Theorems.hex_b8.hex_8a.Thm_GlobalTheory_MeanTop_Inhab_page_params
-- name    : GlobalTheory.MeanTop.Inhab.page_params
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:46:34.387476+00:00
-- url     : https://prove2.me/theorems/b88ae77c-0dfe-503c-9ee4-ec756b8a25e4
-- title:
--   Inhab: page params
-- statement:
--   The Inhab construction uses the page params property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L362-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L362-L398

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

theorem GlobalTheory.MeanTop.Inhab.page_params (D : D7) (N kc : ℕ) (x S η : ℝ) (hrd : 4 ≤ D.host.rdE) (hx : 2187 ≤ x) (h1 : Real.log D.host.rdE ≤ x)
    (h2 : |dlogL D 1| ≤ x) (hk : kc < N) (hS0 : 0 ≤ S) (hS : ((kc : ℝ) + 1) * S ≤ Real.exp x)
    (hη : ((kc : ℝ) + 1) * η ≤ Real.exp x) : PageParams (page D N kc x S η) := by sorry
