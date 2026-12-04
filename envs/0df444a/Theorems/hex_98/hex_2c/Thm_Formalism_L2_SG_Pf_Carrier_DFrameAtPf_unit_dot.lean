-- Prove2me | Theorems.hex_98.hex_2c.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_unit_dot
-- name    : Formalism.L2.SG.Pf.Carrier.DFrameAtPf.unit_dot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:37:39.73553+00:00
-- url     : https://prove2.me/theorems/982caee5-1985-57ee-aea4-acf3459e9a9b
-- title:
--   DFrame At Pf: unit dot
-- statement:
--   The DFrame At Pf construction uses the unit dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfB.lean#L82-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfB.lean#L82-L94

import Mathlib
import Definitions.hex_15.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfA
import Definitions.hex_38.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.DFrameAtPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.PtRepPf
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ}

theorem Formalism.L2.SG.Pf.Carrier.DFrameAtPf.unit_dot (v : Fin k → ℂ) (hv : v ≠ 0) :
    star (((eN v : ℂ))⁻¹ • v) ⬝ᵥ (((eN v : ℂ))⁻¹ • v) = 1 := by sorry
