-- Prove2me | Theorems.hex_a0.hex_11.Thm_GlobalTheory_Chain_ItPairCompare_cross_iff
-- name    : GlobalTheory.Chain.ItPairCompare.cross_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:09:36.900704+00:00
-- url     : https://prove2.me/theorems/a01179cb-6d30-5b3d-ba78-492707524778
-- title:
--   It Pair Compare: cross iff
-- statement:
--   The It Pair Compare construction uses the cross iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParIffStepGap.lean#L50-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParIffStepGap.lean#L50-L74

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0d.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilSignShift
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilSignShift (NcGapGt NcGapGe minSig shiftPar alV alW lamS lamT StepGap StepWeil VacVec fockOf)
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.ItPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Chain.ItPairCompare.cross_iff {p q : ℕ} {l₁ l₂ : List ℚ} (hp : p = l₁.length) (hq : q = l₂.length) (P : ℚ → Prop) :
    (∀ a b : Formalism.BasicNotions.TH.Ix p q, ¬ sameBlock a b → P (ofBlocks l₁ l₂ a - ofBlocks l₁ l₂ b)) ↔
      ∀ x ∈ signed l₁ l₂ 0, ∀ y ∈ signed l₁ l₂ 0, x.2 ≠ y.2 → P (x.1 - y.1) := by sorry
