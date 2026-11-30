-- Prove2me | Theorems.hex_66.hex_33.Thm_Formalism_MainNotions_DIV_HookProducts_HookLengthProduct_prod_range_pos
-- name    : Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.prod_range_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:28:33.188851+00:00
-- url     : https://prove2.me/theorems/66337c81-aaf2-5b2d-831b-42a976d0e4f1
-- title:
--   Hook Length Product: prod range pos
-- statement:
--   The Hook Length Product construction uses the prod range pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HookProd.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HookProd.lean#L39-L42

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts
open Formalism.MainNotions.DIV.HookProducts.HookLengthProduct
open Finset

theorem Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.prod_range_pos (m : ℕ) (hm : 1 ≤ m) (f : ℕ → ℕ) :
    ∏ c ∈ range m, f c = f 0 * ∏ c ∈ range (m - 1), f (c + 1) := by sorry
