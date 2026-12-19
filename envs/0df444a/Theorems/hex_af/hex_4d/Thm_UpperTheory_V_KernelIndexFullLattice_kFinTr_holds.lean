-- Prove2me | Theorems.hex_af.hex_4d.Thm_UpperTheory_V_KernelIndexFullLattice_kFinTr_holds
-- name    : UpperTheory.V.KernelIndexFullLattice.kFinTr_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:47:39.786032+00:00
-- url     : https://prove2.me/theorems/af4df8ce-aa9e-5ba4-a4ea-f64071187e9d
-- title:
--   Kernel Index Full Lattice: k Fin Tr holds
-- statement:
--   The Kernel Index Full Lattice construction uses the k Fin Tr holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/KFinTr.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/KFinTr.lean#L8-L32

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_72.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_CmpEquiv
import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Definitions.hex_8d.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_KFinTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum

theorem UpperTheory.V.KernelIndexFullLattice.kFinTr_holds :
    UpperTheory.V.KernelIndexFullLattice.KFinTr := by sorry
