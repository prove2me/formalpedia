-- Prove2me | Theorems.hex_99.hex_1b.Thm_P2M_PositivityTheory_RgUd_T_Nil_Orb_BStep_inf_subgroupOf__645e4048c5e7
-- name    : P2M_PositivityTheory_RgUd_T_Nil_Orb_BStep_inf_subgroupOf__645e4048c5e7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:11:46.998993+00:00
-- url     : https://prove2.me/theorems/991bfa82-773c-4b10-b5bb-ce10cadd76a9
-- title:
--   P2 M Positivity Theory Rg Ud T Nil Orb BStep inf subgroup Of  645e4048c5e7: P2 M Positivity Theory Rg Ud T Nil Orb BStep inf subgroup Of  645e4048c5e7
-- statement:
--   The P2 M Positivity Theory Rg Ud T Nil Orb BStep inf subgroup Of  645e4048c5e7 construction uses the P2 M Positivity Theory Rg Ud T Nil Orb BStep inf subgroup Of  645e4048c5e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusInduction/IsCompactSubgroupOf.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusInduction/IsCompactSubgroupOf.lean#L29-L32

import Definitions.hex_9a.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_PieceCount
import Definitions.hex_e5.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_IsCompactSubgroupOf
import Theorems.hex_4f.hex_00.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_contSMul
import Theorems.hex_13.hex_eb.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_contSMulH
import Theorems.hex_14.hex_81.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_lcH
import Theorems.hex_80.hex_b3.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_lcSp
import Theorems.hex_99.hex_d7.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_scH
import Theorems.hex_ae.hex_68.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_t2Sp
import Theorems.hex_69.hex_66.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_tdH
import Theorems.hex_81.hex_6e.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_tdSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker MulAction
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BStep
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local instance] t2Sp lcSp tdSp contSMul lcH tdH scH contSMulH

theorem P2M_PositivityTheory_RgUd_T_Nil_Orb_BStep_inf_subgroupOf__645e4048c5e7 {G : Type*} [Group G] (A B G' : Subgroup G) :
    (A ⊓ B).subgroupOf G' = A.subgroupOf G' ⊓ B.subgroupOf G' := by sorry

alias «PositivityTheory».«RgUd».«T».«Nil».«Orb».«BStep».«inf_subgroupOf'» := P2M_PositivityTheory_RgUd_T_Nil_Orb_BStep_inf_subgroupOf__645e4048c5e7
