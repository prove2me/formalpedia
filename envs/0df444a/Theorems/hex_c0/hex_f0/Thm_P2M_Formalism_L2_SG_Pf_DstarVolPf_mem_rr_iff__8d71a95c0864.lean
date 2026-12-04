-- Prove2me | Theorems.hex_c0.hex_f0.Thm_P2M_Formalism_L2_SG_Pf_DstarVolPf_mem_rr_iff__8d71a95c0864
-- name    : P2M_Formalism_L2_SG_Pf_DstarVolPf_mem_rr_iff__8d71a95c0864
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:41.545908+00:00
-- url     : https://prove2.me/theorems/c0f0e605-c7db-5d0d-933b-868c05d9a1a5
-- title:
--   P2 M Formalism L2 SG Pf Dstar Vol Pf mem rr iff  8d71a95c0864: P2 M Formalism L2 SG Pf Dstar Vol Pf mem rr iff  8d71a95c0864
-- statement:
--   The P2 M Formalism L2 SG Pf Dstar Vol Pf mem rr iff  8d71a95c0864 construction uses the P2 M Formalism L2 SG Pf Dstar Vol Pf mem rr iff  8d71a95c0864 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DstarVolPf.lean#L74-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DstarVolPf.lean#L74-L84

import Mathlib
import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovMeas
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_84.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiniteLevelVolumeOfMeasure
import Definitions.hex_e6.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarVolPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.DstarVolPf
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.Theta
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {I : Formalism.MainNotions.S.AutInst} (hb : AdBridgeIso I)

theorem P2M_Formalism_L2_SG_Pf_DstarVolPf_mem_rr_iff__8d71a95c0864 (x : I.GA) :
    x ∈ Formalism.MainNotions.LeviCoordinates.rr_GF I ↔ toHA I hb x ∈ HFinIn (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF I.F) I.cm.sig I.J := by sorry

alias «Formalism».«L2».«SG».«Pf».«DstarVolPf».«mem_rr_iff'» := P2M_Formalism_L2_SG_Pf_DstarVolPf_mem_rr_iff__8d71a95c0864
