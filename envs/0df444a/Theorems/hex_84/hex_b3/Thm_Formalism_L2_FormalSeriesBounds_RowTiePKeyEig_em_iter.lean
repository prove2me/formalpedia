-- Prove2me | Theorems.hex_84.hex_b3.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_em_iter
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.em_iter
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:47:03.613692+00:00
-- url     : https://prove2.me/theorems/84b3ac6e-0cd1-5b26-84e3-0f2405729ac2
-- title:
--   Row Tie PKey Eig: em iter
-- statement:
--   The Row Tie PKey Eig construction uses the em iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigB.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigB.lean#L18-L28

import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Definitions.hex_83.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyJointDef
import Definitions.hex_81.hex_34.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeichDef
import Definitions.hex_5f.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj GmExArith
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.em_iter (x : O) (a : ZMod d) (k : ℕ) : V.MM (K.em (a + k) x - K.em a x ^ V.l ^ k) := by sorry
