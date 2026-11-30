-- Prove2me | Theorems.hex_d8.hex_55.Thm_LateralTheory_DivDb_ChainPf_dAt_C
-- name    : LateralTheory.DivDb.ChainPf.dAt_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:50:28.791685+00:00
-- url     : https://prove2.me/theorems/d855ee5d-c351-5f9c-8ffb-ac5e1567f579
-- title:
--   Chain Pf: d At C
-- statement:
--   The Chain Pf construction uses the d At C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ChainPf.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ChainPf.lean#L47-L48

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

theorem LateralTheory.DivDb.ChainPf.dAt_C (a : C) (x Y : Mat C N) : dAt (MvPolynomial.C a : MP C N) x Y = 0 := by sorry
