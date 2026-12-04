-- Prove2me | Theorems.hex_69.hex_fb.Thm_Formalism_L2_SG_Pf_WuBL_wT_off
-- name    : Formalism.L2.SG.Pf.WuBL.wT_off
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:03:16.345534+00:00
-- url     : https://prove2.me/theorems/69fb81b1-0473-526d-82b7-4b973b8fed4e
-- title:
--   Wu BL: w T off
-- statement:
--   The Wu BL construction uses the w T off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuBesselLoc.lean#L145-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuBesselLoc.lean#L145-L159

import Mathlib
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_fb.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBesselLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuBL
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem Formalism.L2.SG.Pf.WuBL.wT_off (C : Choice X θ) (u : D.what₂.Word) (τ : D.what₂.Tau) (m : Formalism.FourierDecayAlt.B.Mat D.R.k D.R.rS)
    (hm : m ∉ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)) : wT C u τ m = 0 := by sorry
