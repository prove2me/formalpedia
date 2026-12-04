-- Prove2me | Theorems.hex_8b.hex_1c.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_Qexpr_smul
-- name    : Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.Qexpr_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:06:30.569678+00:00
-- url     : https://prove2.me/theorems/8b1c3a07-2c22-5603-9422-ee0e37b21f87
-- title:
--   Nilradical Hermitian Frames: Qexpr smul
-- statement:
--   The Nilradical Hermitian Frames construction uses the Qexpr smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MPFConjTranspose.lean#L148-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MPFConjTranspose.lean#L148-L160

import Mathlib
import Definitions.hex_43.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_VolumeZeroFintype
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_0b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MPFConjTranspose
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
variable {ι : Type*} {n r : ℕ}

theorem Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.Qexpr_smul (T T' : ℝ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (d : ℂ) :
    Qexpr T T' (d • Z) d = ((∏ l ∈ Finset.Icc 1 r, d ^ l) * (d * conj d) ^ (r + 1)) * Fval T T' Z := by sorry
