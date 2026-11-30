-- Prove2me | Theorems.hex_54.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_IntM_of_MT
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.IntM.of_MT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:35:51.811641+00:00
-- url     : https://prove2.me/theorems/54adcc31-e17f-5ec7-8294-a06bd15af980
-- title:
--   Int M: of MT
-- statement:
--   The Int M construction uses the of MT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L61-L62

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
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
open RowTiePE0 RowTiePKey RowTiePProj
variable {C : Type} [Field C] {V : VF C} {n : ℕ}
variable {A A' : ℕ → Matrix (Fin n) (Fin n) C} {B B' : Matrix (Fin n) (Fin n) C}

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.IntM.of_MT (h : MT V A B) (hA : ∀ k, IntM V (A k)) : IntM V B := by sorry
