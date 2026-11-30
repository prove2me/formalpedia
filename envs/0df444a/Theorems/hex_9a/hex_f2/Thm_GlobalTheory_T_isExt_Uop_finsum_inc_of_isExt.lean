-- Prove2me | Theorems.hex_9a.hex_f2.Thm_GlobalTheory_T_isExt_Uop_finsum_inc_of_isExt
-- name    : GlobalTheory.T.isExt_Uop_finsum_inc_of_isExt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:36:20.462052+00:00
-- url     : https://prove2.me/theorems/9af20835-3dff-425e-b60f-19873fa8bb24
-- title:
--   T: is Ext Uop finsum inc of is Ext
-- statement:
--   The T construction uses the is Ext Uop finsum inc of is Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UopIsExtStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UopIsExtStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UopIsExt
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_92.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UopIsExtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isExt_Uop_finsum_inc_of_isExt : ∀ (D : D7) (u : D.what₂.Word) (X : Ch D u) (i : ℕ) (M : PtModel X i) (v : X.A.vT) (φ : Fn X i) (Φ : M.Pt → M.Val), M.IsExt φ Φ → M.IsExt (Uop X i v φ) (fun p => ∑ᶠ p₁ ∈ {p₁ | M.Inc v p p₁}, Φ p₁) := by sorry
