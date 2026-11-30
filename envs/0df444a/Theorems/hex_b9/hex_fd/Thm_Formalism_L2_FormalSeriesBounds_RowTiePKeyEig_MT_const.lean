-- Prove2me | Theorems.hex_b9.hex_fd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_MT_const
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.MT.const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:35:52.712743+00:00
-- url     : https://prove2.me/theorems/b9fd030c-640b-50bc-9ecb-07041be0f69b
-- title:
--   MT: const
-- statement:
--   The MT construction uses the const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L29-L30

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const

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

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.MT.const (B : Matrix (Fin n) (Fin n) C) : MT V (fun _ => B) B := by sorry
