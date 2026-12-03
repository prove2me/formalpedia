-- Prove2me | Theorems.hex_75.hex_9c.Thm_Formalism_L2_Col_rll_mem_dLat
-- name    : Formalism.L2.Col.rll_mem_dLat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:23:18.266153+00:00
-- url     : https://prove2.me/theorems/759c94b1-637d-5eab-9efd-03d1953d3fe2
-- title:
--   Col: rll mem d Lat
-- statement:
--   The Col construction uses the rll mem d Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocT.lean#L146-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocT.lean#L146-L147

import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {E : Type} [Field E] [NumberField E] (n : ℕ) [NeZero n]

theorem Formalism.L2.Col.rll_mem_dLat (c : E) (x : Fin n → E) :
    x ∈ rll_dLat n c ↔ (∀ i, i ≠ lastIdx n → x i ∈ intOE E) ∧ c * x (lastIdx n) ∈ intOE E := by sorry
