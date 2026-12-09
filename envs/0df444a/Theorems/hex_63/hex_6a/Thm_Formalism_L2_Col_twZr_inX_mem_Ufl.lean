-- Prove2me | Theorems.hex_63.hex_6a.Thm_Formalism_L2_Col_twZr_inX_mem_Ufl
-- name    : Formalism.L2.Col.twZr_inX_mem_Ufl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:06:15.824205+00:00
-- url     : https://prove2.me/theorems/636aebd3-bb72-5682-8874-f290b6aa3172
-- title:
--   Col: tw Zr in X mem Ufl
-- statement:
--   The Col construction uses the tw Zr in X mem Ufl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwZero.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwZero.lean#L66-L70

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

theorem Formalism.L2.Col.twZr_inX_mem_Ufl (x : Fin n → k) (i : ℕ) : Loc.inX k n c x ∈ Loc.Ufl k n c i := by sorry
