-- Prove2me | Theorems.hex_6c.hex_fa.Thm_LateralTheory_DivDb_ChainPf_dAt_lin
-- name    : LateralTheory.DivDb.ChainPf.dAt_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:50:23.01073+00:00
-- url     : https://prove2.me/theorems/6cfa19cc-d62e-4fd5-9514-a9b327a222c0
-- title:
--   Chain Pf: d At lin
-- statement:
--   The Chain Pf construction uses the d At lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ChainPf.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ChainPf.lean#L26-L31

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ChainPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N M : ℕ}

theorem LateralTheory.DivDb.ChainPf.dAt_lin (φ : Mat C N →ₗ[C] Mat C M) (x Y : Mat C N) (q : Fin M × Fin M) :
    dAt (lin φ q) x Y = φ Y q.1 q.2 := by sorry
