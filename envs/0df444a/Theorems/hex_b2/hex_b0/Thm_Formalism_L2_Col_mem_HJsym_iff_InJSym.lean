-- Prove2me | Theorems.hex_b2.hex_b0.Thm_Formalism_L2_Col_mem_HJsym_iff_InJSym
-- name    : Formalism.L2.Col.mem_HJsym_iff_InJSym
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:46:24.853553+00:00
-- url     : https://prove2.me/theorems/b2b0edd6-f6b1-53e1-a24f-2dad7ed46d8b
-- title:
--   Col: mem HJsym iff In JSym
-- statement:
--   The Col construction uses the mem HJsym iff In JSym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L34-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L34-L113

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
variable {κ : Type} [CommRing κ] {k' : Type} [Field k']

theorem Formalism.L2.Col.mem_HJsym_iff_InJSym (e : κ ≃+* k') {n k rS t j : ℕ} (ht : 0 < t) (hn : n ≤ k + 2 * rS + 1 + j * t + 1)
    (h : k + 2 * rS + 1 ≤ n) (M : GL (Fin n) κ) :
    M ∈ HJsym κ n k (k + 2 * rS + 1) t j rS h ↔
      Formalism.L2.Forms.InJSym k rS t false ((M : Matrix (Fin n) (Fin n) κ).map e) := by sorry
