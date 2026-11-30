-- Prove2me | Theorems.hex_65.hex_2f.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_mem_pow_iff
-- name    : Formalism.L2.FormalSeriesBounds.UpFBr.mem_pow_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:23:36.836411+00:00
-- url     : https://prove2.me/theorems/652f7821-7e6b-5a07-99f1-44d732356479
-- title:
--   Up FBr: mem pow iff
-- statement:
--   The Up FBr construction uses the mem pow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrRP.lean#L143-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrRP.lean#L143-L173

import Definitions.hex_ef.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrR
import Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open ValuationFitting
variable {C : Type} [Field C] (V : VF C)
variable {V}
variable (V)
variable {V}
variable (V)
variable {V}

theorem Formalism.L2.FormalSeriesBounds.UpFBr.mem_pow_iff (n : ℕ) (x : V.RR) :
    x ∈ (Ideal.span {((V.l : ℕ) : V.RR)} ^ n • ⊤ : Submodule V.RR V.RR) ↔ V.Ge n (x : C) := by sorry
