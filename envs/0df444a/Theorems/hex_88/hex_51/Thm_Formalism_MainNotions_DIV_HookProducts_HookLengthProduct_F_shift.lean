-- Prove2me | Theorems.hex_88.hex_51.Thm_Formalism_MainNotions_DIV_HookProducts_HookLengthProduct_F_shift
-- name    : Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.F_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:05:31.155502+00:00
-- url     : https://prove2.me/theorems/88516f18-fe1a-4d8d-9cc8-5df209f517b3
-- title:
--   Hook Length Product: F shift
-- statement:
--   The Hook Length Product construction uses the F shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HookProd.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HookProd.lean#L105-L113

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

theorem Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.F_shift (n : ℕ) (a : ℕ → ℕ) (h1 : ∀ i < n, 1 ≤ a i) :
    F n a = (∏ i ∈ range n, (a i + n - 1 - i)) * F n (fun i => a i - 1) := by sorry
