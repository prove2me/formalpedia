-- Prove2me | Theorems.hex_7a.hex_f0.Thm_UpperTheory_V_KernelIndexFullLattice_cmpForm_holds
-- name    : UpperTheory.V.KernelIndexFullLattice.cmpForm_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:45:11.172463+00:00
-- url     : https://prove2.me/theorems/7af07e00-29ae-5423-95d8-e304c3f5035d
-- title:
--   Kernel Index Full Lattice: cmp Form holds
-- statement:
--   The Kernel Index Full Lattice construction uses the cmp Form holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/CmpForm.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/CmpForm.lean#L7-L15

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_22.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_LiftCmp
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_CmpForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum

theorem UpperTheory.V.KernelIndexFullLattice.cmpForm_holds :
    UpperTheory.V.KernelIndexFullLattice.CmpForm := by sorry
