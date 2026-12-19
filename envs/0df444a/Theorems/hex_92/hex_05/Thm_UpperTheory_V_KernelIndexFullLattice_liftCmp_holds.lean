-- Prove2me | Theorems.hex_92.hex_05.Thm_UpperTheory_V_KernelIndexFullLattice_liftCmp_holds
-- name    : UpperTheory.V.KernelIndexFullLattice.liftCmp_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:40:50.718246+00:00
-- url     : https://prove2.me/theorems/92059d07-b12b-5a9e-9b8f-0f6d576a385b
-- title:
--   Kernel Index Full Lattice: lift Cmp holds
-- statement:
--   The Kernel Index Full Lattice construction uses the lift Cmp holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/LiftCmp.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/LiftCmp.lean#L7-L18

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_17.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_QuotMk
import Definitions.hex_22.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_LiftCmp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.DiscSpec
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum

theorem UpperTheory.V.KernelIndexFullLattice.liftCmp_holds :
    UpperTheory.V.KernelIndexFullLattice.LiftCmp := by sorry
