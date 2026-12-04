-- Prove2me | Theorems.hex_da.hex_7d.Thm_GlobalTheory_T_monodromyTensorSemistablePeriodRing_surjective
-- name    : GlobalTheory.T.monodromyTensorSemistablePeriodRing_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:50:16.30101+00:00
-- url     : https://prove2.me/theorems/da7d00be-f004-584f-8ddd-f417f03bd757
-- title:
--   T: monodromy Tensor Semistable Period Ring surjective
-- statement:
--   The T construction uses the monodromy Tensor Semistable Period Ring surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyTensorSemistablePeriodRingSurjectiveStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyTensorSemistablePeriodRingSurjectiveStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTensorSemistablePeriodRingSurjective
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_78.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTensorSemistablePeriodRingSurjectiveStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.monodromyTensorSemistablePeriodRing_surjective : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V], Function.Surjective (monV P ℚ_[l] V) := by sorry
