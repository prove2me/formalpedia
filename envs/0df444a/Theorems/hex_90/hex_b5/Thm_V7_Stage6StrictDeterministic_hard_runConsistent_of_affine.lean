-- Prove2me | Theorems.hex_90.hex_b5.Thm_V7_Stage6StrictDeterministic_hard_runConsistent_of_affine
-- name    : V7.Stage6StrictDeterministic.hard_runConsistent_of_affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:33:49.409937+00:00
-- url     : https://prove2.me/theorems/90b5b487-0602-5c0d-bd97-261f8f4eb8a7
-- title:
--   Stage6 Strict Deterministic: hard run Consistent of affine
-- statement:
--   Exact transcript coupling: exactness is transported observation by
--   observation, while the causal prefix/query equations are literally unchanged.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/Indistinguishability.lean#L18-L29
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/Indistinguishability.lean#L18-L29

import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
import Definitions.hex_28.hex_ce.Def_V7_Proofs_Stage6StrictDeterministic_Indistinguishability
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hard_runConsistent_of_affine {method : StrictLocalMethod} {eps H : ℝ}
    {trace : StrictTranscript}
    (haffine : StrictRunConsistent method (strictAffineOracle eps method.x0) trace)
    (hleft : ∀ obs ∈ trace, obs.point 0 - method.x0 0 < H) :
    StrictRunConsistent method (hardOracle eps method.x0 H) trace := by sorry
