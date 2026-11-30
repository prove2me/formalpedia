-- Prove2me | Theorems.hex_94.hex_fc.Thm_P2M_LateralTheory_DivDb_DiagScalar__p_mul_17f2d14e48a4
-- name    : P2M_LateralTheory_DivDb_DiagScalar__p_mul_17f2d14e48a4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:29.733518+00:00
-- url     : https://prove2.me/theorems/94fccc66-1799-5463-aba0-04c97fa70dda
-- title:
--   P2 M Lateral Theory Div Db Diag Scalar  p mul 17f2d14e48a4: P2 M Lateral Theory Div Db Diag Scalar  p mul 17f2d14e48a4
-- statement:
--   The P2 M Lateral Theory Div Db Diag Scalar  p mul 17f2d14e48a4 construction uses the P2 M Lateral Theory Div Db Diag Scalar  p mul 17f2d14e48a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DiagScalar2.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DiagScalar2.lean#L16-L21

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_6f.hex_d4.Def_Development_EtaleCohomology_DivisorCycles_DiagScalar2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DiagScalar₂
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}

theorem P2M_LateralTheory_DivDb_DiagScalar__p_mul_17f2d14e48a4 (p : Fin n → Mat C N) (hp : Sys p) (e : Fin n → C) (j : Fin n) :
    p j * (∑ i, e i • p i) = e j • p j := by sorry

alias «LateralTheory».«DivDb».«DiagScalar₂».«p_mul» := P2M_LateralTheory_DivDb_DiagScalar__p_mul_17f2d14e48a4
