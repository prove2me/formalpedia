-- Prove2me | Theorems.hex_b3.hex_85.Thm_P2M_LateralTheory_DivDb_DiagScalar__root_of_eig_7c8fccdf18e4
-- name    : P2M_LateralTheory_DivDb_DiagScalar__root_of_eig_7c8fccdf18e4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:30.624724+00:00
-- url     : https://prove2.me/theorems/b385cfa7-e19d-5aeb-a3a1-05b301bb8cb3
-- title:
--   P2 M Lateral Theory Div Db Diag Scalar  root of eig 7c8fccdf18e4: P2 M Lateral Theory Div Db Diag Scalar  root of eig 7c8fccdf18e4
-- statement:
--   The P2 M Lateral Theory Div Db Diag Scalar  root of eig 7c8fccdf18e4 construction uses the P2 M Lateral Theory Div Db Diag Scalar  root of eig 7c8fccdf18e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DiagScalar2.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DiagScalar2.lean#L37-L42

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

theorem P2M_LateralTheory_DivDb_DiagScalar__root_of_eig_7c8fccdf18e4 (Y : Mat C N) (μ : C) (v : Fin N → C) (hv : v ≠ 0) (h : Y *ᵥ v = μ • v) :
    Y.charpoly.IsRoot μ := by sorry

alias «LateralTheory».«DivDb».«DiagScalar₂».«root_of_eig» := P2M_LateralTheory_DivDb_DiagScalar__root_of_eig_7c8fccdf18e4
