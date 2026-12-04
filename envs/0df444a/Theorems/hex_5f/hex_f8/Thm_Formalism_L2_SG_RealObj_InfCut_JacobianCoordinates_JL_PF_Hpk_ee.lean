-- Prove2me | Theorems.hex_5f.hex_f8.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_PF_Hpk_ee
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.PF.Hpk_ee
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:48:57.143186+00:00
-- url     : https://prove2.me/theorems/5ff848ce-4821-5ba4-bb4d-6ffb56630d3d
-- title:
--   PF: Hpk ee
-- statement:
--   The PF construction uses the Hpk ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HpkMulVecEs.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HpkMulVecEs.lean#L82-L86

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_da.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HpkMulVecEs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.PF
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
variable (k r : ℕ)

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.PF.Hpk_ee (a b : Fin r) : Formalism.QuantumDeterminants.Hpk k r (Formalism.QuantumDeterminants.eI k r a) (Formalism.QuantumDeterminants.eI k r b) = 0 := by sorry
