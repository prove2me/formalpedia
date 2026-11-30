-- Prove2me | Theorems.hex_a2.hex_bc.Thm_GlobalTheory_MeanTop_Inhab_joint
-- name    : GlobalTheory.MeanTop.Inhab.joint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:46:37.281637+00:00
-- url     : https://prove2.me/theorems/a2bccaaf-a4e4-5ab1-8b03-56387156b267
-- title:
--   Inhab: joint
-- statement:
--   The Inhab construction uses the joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L417-L483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L417-L483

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

theorem GlobalTheory.MeanTop.Inhab.joint {D : D7} (Y : ShimX D.what₂.Tau) (K : Type) [Field K] [NumberField K] [StarRing K] (kc c0 : ℕ) (CI Ce C2 : ℝ)
    (hCe : 0 ≤ Ce) (hC2 : 0 ≤ C2) (h1 : 1 ≤ kc) (h2 : kc < Y.j) (h3 : Y.N - Y.j < Y.j) (hrd : 4 ≤ D.host.rdE)
    (hbad : Y.lev.card ≤ 15)
    (sl : ℝ → (D.what₂.Tau → Fin Y.N → ℝ) → Y.Comp → ℝ) (hsl : ∀ B u, GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.IsSlope Y B u (sl B u)) :
    ∃ (P : SlopeBoundParameters) (F : SlopeBoundLiftData K P) (W : Wts D.what₂.Tau Y.N), W.kc = kc ∧ W.c0 = c0 ∧ PageParams P ∧ MeanTie Y F W shifts CI ∧
      LiftTie Y F W ∧ MeanSizes Y W shifts ∧ SumBound P W shifts Ce C2 ∧
      ∃ e : Y.Comp ≃ F.ι, ∀ c, F.sl (e c) = sl (bZero Y W) (reWt W.u') c := by sorry
