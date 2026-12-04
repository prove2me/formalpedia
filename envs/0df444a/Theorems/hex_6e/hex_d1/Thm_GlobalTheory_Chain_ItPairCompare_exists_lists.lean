-- Prove2me | Theorems.hex_6e.hex_d1.Thm_GlobalTheory_Chain_ItPairCompare_exists_lists
-- name    : GlobalTheory.Chain.ItPairCompare.exists_lists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:25.648067+00:00
-- url     : https://prove2.me/theorems/6ed18826-8938-57ee-985c-bfe4a80451bd
-- title:
--   It Pair Compare: exists lists
-- statement:
--   The It Pair Compare construction uses the exists lists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParIffStepGap.lean#L122-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParIffStepGap.lean#L122-L181

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0d.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilSignShift
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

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

theorem GlobalTheory.Chain.ItPairCompare.exists_lists {t : ℕ} (ht : 1 ≤ t) {S S' : SPar} (hne : S.Nonempty)
    (inj : ∀ x, (x, true) ∈ S → (x, false) ∉ S)
    (big : ∀ x s, (x, s) ∈ S → ((t : ℚ) + 3) / 2 ≤ |x|)
    (int : ∀ x s, (x, s) ∈ S → ∃ z : ℤ, x = ((t : ℚ) + 1) / 2 + z)
    (hS' : ∀ x s, (x, s) ∈ S' ↔ (x ∈ block t ∧ s = true) ∨ (0 < x ∧ (x, s) ∈ S) ∨ (x < 0 ∧ (x, !s) ∈ S)) :
    ∃ al be ga de : List ℚ, HypA t al be ga de ∧ (∀ e ∈ al ++ be ++ ga ++ de, ((t : ℚ) + 3) / 2 ≤ |e|) ∧
      S = signed (al ++ be) (ga ++ de) 0 ∧ S' = signed (al ++ block t ++ de) (ga ++ be) 0 := by sorry
