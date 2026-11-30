-- Prove2me | Theorems.hex_ce.hex_65.Thm_P2M_LateralTheory_DivDb_DiagScalar__vec_of_ec2da883f092
-- name    : P2M_LateralTheory_DivDb_DiagScalar__vec_of_ec2da883f092
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:30.781502+00:00
-- url     : https://prove2.me/theorems/ce655ba8-d234-51ee-83cc-3c8eeb456980
-- title:
--   P2 M Lateral Theory Div Db Diag Scalar  vec of ec2da883f092: P2 M Lateral Theory Div Db Diag Scalar  vec of ec2da883f092
-- statement:
--   The P2 M Lateral Theory Div Db Diag Scalar  vec of ec2da883f092 construction uses the P2 M Lateral Theory Div Db Diag Scalar  vec of ec2da883f092 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DiagScalar2.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DiagScalar2.lean#L23-L29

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

theorem P2M_LateralTheory_DivDb_DiagScalar__vec_of_ec2da883f092 (p : Fin n → Mat C N) (hp : Sys p) (i : Fin n) (v : Fin N → C)
    (hv : ∀ k, k ≠ i → p k *ᵥ v = 0) : p i *ᵥ v = v := by sorry

alias «LateralTheory».«DivDb».«DiagScalar₂».«vec_of» := P2M_LateralTheory_DivDb_DiagScalar__vec_of_ec2da883f092
