-- Prove2me | Theorems.hex_b9.hex_b4.Thm_GlobalTheory_AdmLoc_CycWitness_lowData_T1_T2_T3_of_seventeen_le
-- name    : GlobalTheory.AdmLoc.CycWitness.lowData_T1_T2_T3_of_seventeen_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:12:41.106085+00:00
-- url     : https://prove2.me/theorems/b9b4b20d-2a34-507f-a273-1d2a082c8c13
-- title:
--   Cyc Witness: low Data T1 T2 T3 of seventeen le
-- statement:
--   The Cyc Witness construction uses the low Data T1 T2 T3 of seventeen le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCycOInvPow.lean#L235-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCycOInvPow.lean#L235-L244

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_87.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCycOInvPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc GlobalTheory.AdmLoc.CycWitness
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct

theorem GlobalTheory.AdmLoc.CycWitness.lowData_T1_T2_T3_of_seventeen_le {t : ℕ} (h1 : 1 ≤ t) (h4 : t ≤ 4) {l : ℕ} (hl : 17 ≤ l) :
    (lowData t h1 h4).T1 l ∧ (lowData t h1 h4).T2 l ∧ (lowData t h1 h4).T3 l := by sorry
