-- Prove2me | Theorems.hex_c7.hex_8c.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_mul
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.Cg.mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:06:02.997412+00:00
-- url     : https://prove2.me/theorems/c78c2c51-9fb4-4890-b71c-df7d2c252da2
-- title:
--   Cg: mul
-- statement:
--   The Cg construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L91-L96

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul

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
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.IndAr.Cg.mul {δ : ℝ} {x x' y y' : C} (hx : V.Ge 0 x) (hy' : V.Ge 0 y') (h1 : Cg V δ x x') (h2 : Cg V δ y y') :
    Cg V δ (x * y) (x' * y') := by sorry
