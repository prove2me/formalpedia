-- Prove2me | Theorems.hex_58.hex_42.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_PF_prod
-- name    : Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.PF_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:05:34.488128+00:00
-- url     : https://prove2.me/theorems/58425044-6162-5253-9304-c89e32730a25
-- title:
--   Nilradical Hermitian Frames: PF prod
-- statement:
--   The Nilradical Hermitian Frames construction uses the PF prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MPFConjTranspose.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MPFConjTranspose.lean#L35-L40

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
variable {ι : Type*}

theorem Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.PF_prod {κ : Type*} (s : Finset κ) {f : κ → (ι → ℝ) → ℂ} (h : ∀ k ∈ s, f k ∈ PF ι) :
    (fun y => ∏ k ∈ s, f k y) ∈ PF ι := by sorry
