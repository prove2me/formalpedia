-- Prove2me | Theorems.hex_be.hex_bf.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_zero
-- name    : GroundTheory.PAdicHodge.IsPerfectoidField.untilt_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:36:49.506742+00:00
-- url     : https://prove2.me/theorems/bebfad6d-f857-4523-9e9c-80f9e855556a
-- title:
--   Is Perfectoid Field: untilt zero
-- statement:
--   The Is Perfectoid Field construction uses the untilt zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/KerTheta.lean#L170-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/KerTheta.lean#L170-L171

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_37.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LeSpanSingletonOfForallMemEq
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open WittVector
open GroundTheory.PAdicHodge.IsPerfectoidField
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p

theorem GroundTheory.PAdicHodge.IsPerfectoidField.untilt_zero : PreTilt.untilt (0 : 𝒪♭) = 0 := by sorry
