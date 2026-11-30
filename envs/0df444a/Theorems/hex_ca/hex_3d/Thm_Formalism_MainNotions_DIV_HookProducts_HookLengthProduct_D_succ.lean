-- Prove2me | Theorems.hex_ca.hex_3d.Thm_Formalism_MainNotions_DIV_HookProducts_HookLengthProduct_D_succ
-- name    : Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.D_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:05:29.726664+00:00
-- url     : https://prove2.me/theorems/ca3d4bd3-539e-5bc3-8810-debcc7de1e61
-- title:
--   Hook Length Product: D succ
-- statement:
--   The Hook Length Product construction uses the D succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HookProd.lean#L50-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HookProd.lean#L50-L66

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

theorem Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.D_succ (m : ℕ) (a : ℕ → ℕ) :
    D (m + 1) a = (∏ i ∈ range m, (a i + m - a m - i)) * D m a := by sorry
