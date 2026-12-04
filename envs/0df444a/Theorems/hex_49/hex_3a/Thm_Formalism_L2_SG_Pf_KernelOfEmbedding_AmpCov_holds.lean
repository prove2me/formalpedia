-- Prove2me | Theorems.hex_49.hex_3a.Thm_Formalism_L2_SG_Pf_KernelOfEmbedding_AmpCov_holds
-- name    : Formalism.L2.SG.Pf.KernelOfEmbedding.AmpCov_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:37:49.342211+00:00
-- url     : https://prove2.me/theorems/493acfee-ff9f-58a8-8da1-3b840a9098a5
-- title:
--   Kernel Of Embedding: Amp Cov holds
-- statement:
--   The Kernel Of Embedding construction uses the Amp Cov holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PvalFormExistsOf.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PvalFormExistsOf.lean#L14-L15

import Mathlib
import Definitions.hex_e6.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PvalFormExistsAlt
import Definitions.hex_01.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpCovOf
import Definitions.hex_74.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairAmpConstOf
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_2c.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PvalFormExistsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KernelOfEmbedding

theorem Formalism.L2.SG.Pf.KernelOfEmbedding.AmpCov_holds {D : D7} {X : HidaSetting D} (Y : Formalism.L2.SG.Full.Full X) : AmpCov Y := by sorry
