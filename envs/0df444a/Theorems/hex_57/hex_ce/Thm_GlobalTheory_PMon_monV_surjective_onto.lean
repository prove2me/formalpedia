-- Prove2me | Theorems.hex_57.hex_ce.Thm_GlobalTheory_PMon_monV_surjective_onto
-- name    : GlobalTheory.PMon.monV_surjective_onto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:28:13.958668+00:00
-- url     : https://prove2.me/theorems/57ce63cc-0f7d-5a59-a430-c499e4d9f378
-- title:
--   PMon: mon V surjective onto
-- statement:
--   The PMon construction uses the mon V surjective onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyTensorSemistablePeriodRingSurjective.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyTensorSemistablePeriodRingSurjective.lean#L24-L36

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTensorSemistablePeriodRingSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.monV_surjective_onto :
    ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V],
      Function.Surjective (monV P ℚ_[l] V) := by sorry
