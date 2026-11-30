-- Prove2me | Theorems.hex_5b.hex_e3.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_zero
-- name    : GroundTheory.Automorphic.GLnLocal.congruenceSubgroup_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T23:30:19.83678+00:00
-- url     : https://prove2.me/theorems/5be3a519-7b0e-4330-99d3-effe2b2a7627
-- title:
--   GLn Local: congruence Subgroup zero
-- statement:
--   The GLn Local construction uses the congruence Subgroup zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GLnLocal.lean#L212-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GLnLocal.lean#L212-L220

import Mathlib
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open ValuativeRel Topology Filter Set
open GroundTheory.Automorphic.GLnLocal
variable (F : Type*) [Field F] [ValuativeRel F] (n : ℕ)
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GroundTheory.Automorphic.GLnLocal.congruenceSubgroup_zero : congruenceSubgroup F n 0 = integralGL F n := by sorry
