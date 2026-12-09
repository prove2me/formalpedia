-- Prove2me | Theorems.hex_5b.hex_91.Thm_Formalism_L2_Col_twZrExt_inX
-- name    : Formalism.L2.Col.twZrExt_inX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:05:54.513949+00:00
-- url     : https://prove2.me/theorems/5b9138ba-53bb-5885-b9e1-21dec699d2d1
-- title:
--   Col: tw Zr Ext in X
-- statement:
--   The Col construction uses the tw Zr Ext in X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwZero.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwZero.lean#L61-L64

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [Field k] {n c : ℕ}

theorem Formalism.L2.Col.twZrExt_inX (g : (Fin n → k) ≃ₗ[k] (Fin n → k)) (x : Fin n → k) :
    twZrExt (c := c) g (Loc.inX k n c x) = Loc.inX k n c (g x) := by sorry
