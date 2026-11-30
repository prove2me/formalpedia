-- Prove2me | Theorems.hex_58.hex_77.Thm_P2M_LateralTheory_DivDb_DiagScalar__X_vec_c8c694c0fae0
-- name    : P2M_LateralTheory_DivDb_DiagScalar__X_vec_c8c694c0fae0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:26.190133+00:00
-- url     : https://prove2.me/theorems/58774bce-2b77-54be-9d81-ce445208d50b
-- title:
--   P2 M Lateral Theory Div Db Diag Scalar  X vec c8c694c0fae0: P2 M Lateral Theory Div Db Diag Scalar  X vec c8c694c0fae0
-- statement:
--   The P2 M Lateral Theory Div Db Diag Scalar  X vec c8c694c0fae0 construction uses the P2 M Lateral Theory Div Db Diag Scalar  X vec c8c694c0fae0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DiagScalar2.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DiagScalar2.lean#L31-L35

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

theorem P2M_LateralTheory_DivDb_DiagScalar__X_vec_c8c694c0fae0 (p : Fin n → Mat C N) (hp : Sys p) (e : Fin n → C) (i : Fin n) (v : Fin N → C)
    (hv : ∀ k, k ≠ i → p k *ᵥ v = 0) : (∑ k, e k • p k) *ᵥ v = e i • v := by sorry

alias «LateralTheory».«DivDb».«DiagScalar₂».«X_vec» := P2M_LateralTheory_DivDb_DiagScalar__X_vec_c8c694c0fae0
