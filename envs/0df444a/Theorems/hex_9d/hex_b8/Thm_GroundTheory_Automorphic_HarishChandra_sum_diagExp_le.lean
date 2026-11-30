-- Prove2me | Theorems.hex_9d.hex_b8.Thm_GroundTheory_Automorphic_HarishChandra_sum_diagExp_le
-- name    : GroundTheory.Automorphic.HarishChandra.sum_diagExp_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T04:04:21.623949+00:00
-- url     : https://prove2.me/theorems/9db87e1e-7364-41a2-9b50-907f7b7e7f21
-- title:
--   Harish Chandra: sum diag Exp le
-- statement:
--   The Harish Chandra construction uses the sum diag Exp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraCentre/LeadingTerm.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraCentre/LeadingTerm.lean#L21-L26

import Mathlib
import Definitions.hex_0f.hex_cd.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Projection
import Definitions.hex_ec.hex_fa.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Capelli
import Definitions.hex_16.hex_6d.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_LeadingTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
open MvPolynomial
variable {n : ℕ}

theorem GroundTheory.Automorphic.HarishChandra.sum_diagExp_le (m : Fin n × Fin n →₀ ℕ) :
    ((diagExp m).sum fun _ e => e) ≤ m.degree := by sorry
