-- Prove2me | Theorems.hex_a6.hex_29.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_ge_lpow
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.ge_lpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:35:52.292922+00:00
-- url     : https://prove2.me/theorems/a629f7c2-546e-5478-8427-f0d67c7bad0b
-- title:
--   Row Tie PKey Eig: ge lpow
-- statement:
--   The Row Tie PKey Eig construction uses the ge lpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L74-L77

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

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.ge_lpow (k : ℕ) : V.Ge (k : ℝ) ((V.l : C) ^ k) := by sorry
