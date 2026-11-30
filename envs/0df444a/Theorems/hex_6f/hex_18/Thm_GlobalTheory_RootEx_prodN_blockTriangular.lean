-- Prove2me | Theorems.hex_6f.hex_18.Thm_GlobalTheory_RootEx_prodN_blockTriangular
-- name    : GlobalTheory.RootEx.prodN_blockTriangular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T10:38:24.506648+00:00
-- url     : https://prove2.me/theorems/6f18f426-2cc7-419e-b0f5-2b9b7b148538
-- title:
--   Root Ex: prod N block Triangular
-- statement:
--   The Root Ex construction uses the prod N block Triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdNBlockTriangular.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdNBlockTriangular.lean#L23-L28

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_31.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdNBlockTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
open GlobalTheory GlobalTheory.RootEx
variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n] {c : ℕ}

theorem GlobalTheory.RootEx.prodN_blockTriangular {p : ℕ} {g : GL (n ⊕ Fin c) k} (hg : InN p g) :
    g.val.BlockTriangular (lev p) := by sorry
