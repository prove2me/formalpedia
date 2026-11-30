-- Prove2me | Theorems.hex_85.hex_b7.Thm_GlobalTheory_MeanTop_Inhab_exists_wts
-- name    : GlobalTheory.MeanTop.Inhab.exists_wts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:45:03.416078+00:00
-- url     : https://prove2.me/theorems/85b74e04-4118-5581-87d1-e600c32574ca
-- title:
--   Inhab: exists wts
-- statement:
--   The Inhab construction uses the exists wts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L271-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L271-L295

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

theorem GlobalTheory.MeanTop.Inhab.exists_wts (ι : Type) (N kc p T Dd c0 Hb : ℕ) (h1 : 1 ≤ kc) (h2 : kc < p) (h3 : p < N) (h4 : N - p < p)
    (hT : 4 * Dd + 4 ≤ T) : ∃ b0 : ℝ, ∀ b, b0 ≤ b → ∃ W : Wts ι N, W.Hyp ∧ W.IsDiv ∧ W.kc = kc ∧ W.p = p ∧ W.T = T ∧
      W.Dd = Dd ∧ W.c0 = c0 ∧ W.b = b ∧ (Hb : ℤ) ≤ W.h0 ∧ 0 ≤ W.S ∧ ((kc : ℝ) + 1) * W.S ≤ b ∧
      ((kc : ℝ) + 1) * W.eta ≤ b := by sorry
