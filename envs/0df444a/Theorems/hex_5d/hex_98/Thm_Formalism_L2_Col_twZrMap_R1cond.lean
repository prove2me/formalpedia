-- Prove2me | Theorems.hex_5d.hex_98.Thm_Formalism_L2_Col_twZrMap_R1cond
-- name    : Formalism.L2.Col.twZrMap_R1cond
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:06:14.238924+00:00
-- url     : https://prove2.me/theorems/5d98a53a-5e47-5185-8e3b-9adf7dcb4624
-- title:
--   Col: tw Zr Map R1cond
-- statement:
--   The Col construction uses the tw Zr Map R1cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwZero.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwZero.lean#L79-L86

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

theorem Formalism.L2.Col.twZrMap_R1cond (g : (Fin n → k) →ₗ[k] (Fin n → k)) (r : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k))
    (hr : ∀ v, r v = twZrMap g v) : Loc.R1cond k n c r := by sorry
