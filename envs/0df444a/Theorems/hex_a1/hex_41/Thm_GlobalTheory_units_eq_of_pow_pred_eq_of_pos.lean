-- Prove2me | Theorems.hex_a1.hex_41.Thm_GlobalTheory_units_eq_of_pow_pred_eq_of_pos
-- name    : GlobalTheory.units_eq_of_pow_pred_eq_of_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:12:56.823166+00:00
-- url     : https://prove2.me/theorems/a141a7e8-9d0f-5a96-815d-56beb49f0118
-- title:
--   Global Theory: units eq of pow pred eq of pos
-- statement:
--   The Global Theory construction uses the units eq of pow pred eq of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitsEqOfPowPredEqOfValOne.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitsEqOfPowPredEqOfValOne.lean#L59-L65

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_9a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitsEqOfPowPredEqOfValOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open GlobalTheory

theorem GlobalTheory.units_eq_of_pow_pred_eq_of_pos {l : ℕ} [Fact l.Prime] (P : LocPrime l) (LL : FinExt l)
    (u w : (↥(OL LL))ˣ) (h : u ^ (l - 1) = w ^ (l - 1))
    (hu : 0 < P.v LL (algebraMap ↥(OL LL) ↥LL.1 (u : ↥(OL LL)) - 1))
    (hw : 0 < P.v LL (algebraMap ↥(OL LL) ↥LL.1 (w : ↥(OL LL)) - 1)) : u = w := by sorry
