-- Prove2me | Theorems.hex_a1.hex_38.Thm_Formalism_L2_Col_eB_insEquiv
-- name    : Formalism.L2.Col.eB_insEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:59:39.162671+00:00
-- url     : https://prove2.me/theorems/a1386ddc-54a7-588c-a4f2-c71c0ccd3445
-- title:
--   Col: e B ins Equiv
-- statement:
--   The Col construction uses the e B ins Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L247-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L247-L257

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col

theorem Formalism.L2.Col.eB_insEquiv (N c k : ℕ) (hk : k ≤ N) (a : Fin (N + c)) :
    Formalism.L2.Forms.eB N k c hk (insEquiv N c k (N + c) hk rfl a) = a := by sorry
