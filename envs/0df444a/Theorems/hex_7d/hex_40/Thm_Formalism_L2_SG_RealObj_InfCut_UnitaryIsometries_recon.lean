-- Prove2me | Theorems.hex_7d.hex_40.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_recon
-- name    : Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.recon
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:12:35.644052+00:00
-- url     : https://prove2.me/theorems/7d40b0f0-b76c-4afa-ae34-2735d775e4a8
-- title:
--   Unitary Isometries: recon
-- statement:
--   The Unitary Isometries construction uses the recon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L260-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L260-L272

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.recon {m : ℕ} (x : Fin m → Fin n → ℂ) (A : Matrix (Fin m) (Fin m) ℂ) (hA : A * star A = 1) (i : Fin m) :
    ∑ k, star (A i k) • ∑ j, A j k • x j = x i := by sorry
