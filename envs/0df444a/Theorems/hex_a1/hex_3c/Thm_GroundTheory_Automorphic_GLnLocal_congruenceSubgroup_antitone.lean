-- Prove2me | Theorems.hex_a1.hex_3c.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_antitone
-- name    : GroundTheory.Automorphic.GLnLocal.congruenceSubgroup_antitone
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:11:26.913488+00:00
-- url     : https://prove2.me/theorems/a13c5050-0cad-44f1-a584-d7b53b4d6ac1
-- title:
--   GLn Local: congruence Subgroup antitone
-- statement:
--   The GLn Local construction uses the congruence Subgroup antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GLnLocal.lean#L222-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GLnLocal.lean#L222-L226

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

theorem GroundTheory.Automorphic.GLnLocal.congruenceSubgroup_antitone : Antitone (congruenceSubgroup F n) := by sorry
