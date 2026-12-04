-- Prove2me | Theorems.hex_81.hex_22.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_PF_hyp_gram
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.PF.hyp_gram
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:48:54.103902+00:00
-- url     : https://prove2.me/theorems/8122423e-0000-5a65-8d79-d922e49e21b9
-- title:
--   PF: hyp gram
-- statement:
--   The PF construction uses the hyp gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HpkMulVecEs.lean#L134-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HpkMulVecEs.lean#L134-L150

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

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.PF.hyp_gram {n r : ℕ} (ε : Fin n → Bool) (x y : Fin r → Fin n → ℂ) (hxx : ∀ a b, hJ ε (x a) (x b) = 0)
    (hxy : ∀ a b, hJ ε (x a) (y b) = if a = b then 1 else 0) (hyy : ∀ a b, hJ ε (y a) (y b) = 0) :
    ∀ i j : Fin (r + r), hJ ε (Fin.append (fun a => x a + y a) (fun a => x a - y a) i)
        (Fin.append (fun a => x a + y a) (fun a => x a - y a) j) = hypG r i j := by sorry
