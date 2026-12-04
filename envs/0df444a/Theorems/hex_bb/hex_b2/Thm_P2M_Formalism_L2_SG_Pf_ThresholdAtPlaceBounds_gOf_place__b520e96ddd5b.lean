-- Prove2me | Theorems.hex_bb.hex_b2.Thm_P2M_Formalism_L2_SG_Pf_ThresholdAtPlaceBounds_gOf_place__b520e96ddd5b
-- name    : P2M_Formalism_L2_SG_Pf_ThresholdAtPlaceBounds_gOf_place__b520e96ddd5b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:30:59.283568+00:00
-- url     : https://prove2.me/theorems/bbb24b45-072e-5833-beef-e9395ef09865
-- title:
--   P2 M Formalism L2 SG Pf Threshold At Place Bounds g Of place  b520e96ddd5b: P2 M Formalism L2 SG Pf Threshold At Place Bounds g Of place  b520e96ddd5b
-- statement:
--   The P2 M Formalism L2 SG Pf Threshold At Place Bounds g Of place  b520e96ddd5b construction uses the P2 M Formalism L2 SG Pf Threshold At Place Bounds g Of place  b520e96ddd5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ThresholdAtPlaceBounds.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ThresholdAtPlaceBounds.lean#L42-L46

import Mathlib
import Definitions.hex_3e.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThresholdBounds
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_fb.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThresholdAtPlaceBounds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ThresholdAtPlaceBounds
variable {D : D7}

theorem P2M_Formalism_L2_SG_Pf_ThresholdAtPlaceBounds_gOf_place__b520e96ddd5b (e : InfinitePlace D.host.E ≃ D.what₂.Tau) (w : InfinitePlace D.host.E) :
    (Formalism.L2.SG.SpectralTiesReal.gOf D e).place w = Formalism.MainNotions.BridgeLemma.cfgOf D (e w) := by sorry

alias «Formalism».«L2».«SG».«Pf».«ThresholdAtPlaceBounds».«gOf_place'» := P2M_Formalism_L2_SG_Pf_ThresholdAtPlaceBounds_gOf_place__b520e96ddd5b
