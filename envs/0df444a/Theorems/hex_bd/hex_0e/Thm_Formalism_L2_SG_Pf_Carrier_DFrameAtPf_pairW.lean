-- Prove2me | Theorems.hex_bd.hex_0e.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_pairW
-- name    : Formalism.L2.SG.Pf.Carrier.DFrameAtPf.pairW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:37:32.133518+00:00
-- url     : https://prove2.me/theorems/bd0e5e25-30c0-5f0b-bb93-de67cf9cbe00
-- title:
--   DFrame At Pf: pair W
-- statement:
--   The DFrame At Pf construction uses the pair W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfB.lean#L96-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfB.lean#L96-L102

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

theorem Formalism.L2.SG.Pf.Carrier.DFrameAtPf.pairW (F : Fr ε r k) (w y : Fin n → ℂ) (hw : ∀ a, hJ ε (F.e a) w = 0) (hy : ∀ a, hJ ε (F.e a) y = 0) :
    hJ ε w y = -(F.T : ℂ)⁻¹ * hJ ε F.z y * star (hJ ε F.z w) +
      star (wCoord ε F.wb w) ⬝ᵥ wCoord ε F.wb y := by sorry
