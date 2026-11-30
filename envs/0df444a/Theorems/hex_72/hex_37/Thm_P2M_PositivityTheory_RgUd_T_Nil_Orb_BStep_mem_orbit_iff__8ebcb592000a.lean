-- Prove2me | Theorems.hex_72.hex_37.Thm_P2M_PositivityTheory_RgUd_T_Nil_Orb_BStep_mem_orbit_iff__8ebcb592000a
-- name    : P2M_PositivityTheory_RgUd_T_Nil_Orb_BStep_mem_orbit_iff__8ebcb592000a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:55.411289+00:00
-- url     : https://prove2.me/theorems/72377e6d-2028-5ce7-8e6f-43c5e372c7e3
-- title:
--   P2 M Positivity Theory Rg Ud T Nil Orb BStep mem orbit iff  8ebcb592000a: P2 M Positivity Theory Rg Ud T Nil Orb BStep mem orbit iff  8ebcb592000a
-- statement:
--   The P2 M Positivity Theory Rg Ud T Nil Orb BStep mem orbit iff  8ebcb592000a construction uses the P2 M Positivity Theory Rg Ud T Nil Orb BStep mem orbit iff  8ebcb592000a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusInduction/MemOrbitIff.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusInduction/MemOrbitIff.lean#L36-L49

import Definitions.hex_84.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_TraceMulEqZero
import Definitions.hex_f0.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_IsClosedGzS
import Definitions.hex_f1.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_Imports
import Definitions.hex_23.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_MemOrbitIff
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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
attribute [local instance] t2Sp lcSp tdSp contSMul lcH tdH scH contSMulH

theorem P2M_PositivityTheory_RgUd_T_Nil_Orb_BStep_mem_orbit_iff__8ebcb592000a (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) {p q : Sp k n} :
    toT q ∈ orbit (GzS Z) (toT p) ↔ q ∈ orb Z p := by sorry

alias «PositivityTheory».«RgUd».«T».«Nil».«Orb».«BStep».«mem_orbit_iff'» := P2M_PositivityTheory_RgUd_T_Nil_Orb_BStep_mem_orbit_iff__8ebcb592000a
