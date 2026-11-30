-- Prove2me | Theorems.hex_84.hex_54.Thm_GlobalTheory_SplitRowAll_splitRow_at
-- name    : GlobalTheory.SplitRowAll.splitRow_at
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:22:25.190465+00:00
-- url     : https://prove2.me/theorems/84545432-31dd-5521-9504-d511d682b7f6
-- title:
--   Split Row All: split Row at
-- statement:
--   The Split Row All construction uses the split Row at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitRowAt.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitRowAt.lean#L15-L26

import Mathlib
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_SplitRowIffOfIsEmpty
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_5a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimeImpliesPlacesSplitStatement
import Definitions.hex_f1.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldUnramifiedStatement
import Definitions.hex_f6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimePlaceCmTypeConjugateStatement
import Definitions.hex_1b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmHalfTypePlacesMeetConjugatePairsAndCountStatement
import Definitions.hex_76.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitRowAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.FrobeniusOrbits GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
open GlobalTheory GlobalTheory.SplitRowAll

theorem GlobalTheory.SplitRowAll.splitRow_at : ∀ D : D7, SplitRow_at D := by sorry
