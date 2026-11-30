-- Prove2me | Theorems.hex_84.hex_78.Thm_GlobalTheory_MeanTop_Inhab_exists_joint
-- name    : GlobalTheory.MeanTop.Inhab.exists_joint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:48:54.276517+00:00
-- url     : https://prove2.me/theorems/847845fb-e3a9-5551-a6d1-da0a89a759ef
-- title:
--   Inhab: exists joint
-- statement:
--   The Inhab construction uses the exists joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L550-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L550-L563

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

theorem GlobalTheory.MeanTop.Inhab.exists_joint (D : D7) (K : Type) [Field K] [NumberField K] [StarRing K] (N j kc c0 : ℕ) (CI Ce C2 : ℝ)
    (hCe : 0 ≤ Ce) (hC2 : 0 ≤ C2) (h1 : 1 ≤ kc) (h2 : kc < j) (hjN : j < N) (h3 : N - j < j) (hrd : 4 ≤ D.host.rdE) :
    ∃ (Y : ShimX D.what₂.Tau) (P : SlopeBoundParameters) (F : SlopeBoundLiftData K P) (W : Wts D.what₂.Tau Y.N) (A : Shifts),
      Y.N = N ∧ Y.j = j ∧ W.kc = kc ∧ W.c0 = c0 ∧ PageParams P ∧ MeanTie Y F W A CI ∧ LiftTie Y F W ∧ MeanSizes Y W A ∧
      SumBound P W A Ce C2 ∧ A.Proper ∧ (∃ p ∈ A.Pe, 0 < A.e p) ∧ 0 < A.C7 ∧ ∃ c c', F.sl c ≠ F.sl c' := by sorry
