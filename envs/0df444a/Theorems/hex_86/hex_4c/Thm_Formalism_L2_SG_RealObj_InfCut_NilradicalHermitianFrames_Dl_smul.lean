-- Prove2me | Theorems.hex_86.hex_4c.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_Dl_smul
-- name    : Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.Dl_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:05:33.541368+00:00
-- url     : https://prove2.me/theorems/864c5f41-6c51-5403-929b-e1fee0c0458a
-- title:
--   Nilradical Hermitian Frames: Dl smul
-- statement:
--   The Nilradical Hermitian Frames construction uses the Dl smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MPFConjTranspose.lean#L126-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MPFConjTranspose.lean#L126-L130

import Mathlib
import Definitions.hex_43.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_VolumeZeroFintype
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_0b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MPFConjTranspose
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

theorem Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.Dl_smul (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (c : ℂ) (l : ℕ) (hl : l ≤ r + 1) :
    Dl (c • Z) l = c ^ l * Dl Z l := by sorry
