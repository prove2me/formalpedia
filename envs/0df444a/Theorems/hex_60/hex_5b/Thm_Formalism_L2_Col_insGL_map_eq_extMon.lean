-- Prove2me | Theorems.hex_60.hex_5b.Thm_Formalism_L2_Col_insGL_map_eq_extMon
-- name    : Formalism.L2.Col.insGL_map_eq_extMon
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:48:50.863753+00:00
-- url     : https://prove2.me/theorems/605b8616-482c-5d68-9c8b-7d6ce7bdfb1d
-- title:
--   Col: ins GL map eq ext Mon
-- statement:
--   The Col construction uses the ins GL map eq ext Mon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L259-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L259-L272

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

theorem Formalism.L2.Col.insGL_map_eq_extMon {κ : Type} [CommRing κ] {k' : Type} [Field k'] (e : κ ≃+* k') (N c k : ℕ) (hk : k ≤ N) (M : GL (Fin N) κ) :
    ((insGL κ N c k (N + c) hk rfl M : GL (Fin (N + c)) κ) : Matrix (Fin (N + c)) (Fin (N + c)) κ).map e =
      Formalism.L2.Forms.extMon k' N k c hk ((M : Matrix (Fin N) (Fin N) κ).map e) := by sorry
