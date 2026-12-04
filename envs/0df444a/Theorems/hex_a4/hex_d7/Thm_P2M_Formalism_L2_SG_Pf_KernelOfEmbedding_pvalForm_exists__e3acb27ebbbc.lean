-- Prove2me | Theorems.hex_a4.hex_d7.Thm_P2M_Formalism_L2_SG_Pf_KernelOfEmbedding_pvalForm_exists__e3acb27ebbbc
-- name    : P2M_Formalism_L2_SG_Pf_KernelOfEmbedding_pvalForm_exists__e3acb27ebbbc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:48:46.834484+00:00
-- url     : https://prove2.me/theorems/a4d706aa-02b3-5847-a716-89e46c5e8dac
-- title:
--   P2 M Formalism L2 SG Pf Kernel Of Embedding pval Form exists  e3acb27ebbbc: P2 M Formalism L2 SG Pf Kernel Of Embedding pval Form exists  e3acb27ebbbc
-- statement:
--   The P2 M Formalism L2 SG Pf Kernel Of Embedding pval Form exists  e3acb27ebbbc construction uses the P2 M Formalism L2 SG Pf Kernel Of Embedding pval Form exists  e3acb27ebbbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PvalFormExistsAlt.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PvalFormExistsAlt.lean#L14-L16

import Mathlib
import Definitions.hex_2c.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PvalFormExists
import Definitions.hex_85.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_MemPerpMapFlag
import Definitions.hex_e6.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PvalFormExistsAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KernelOfEmbedding
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X} {hF : FinX Y} (W : WittDat X)
  (hI : SIso D.s (sOf hF))

theorem P2M_Formalism_L2_SG_Pf_KernelOfEmbedding_pvalForm_exists__e3acb27ebbbc (hC : AmpCov Y) (hK : PairAmpConst Y) (hN : FibreCountEq hF) :
    ∃ A : AmpDat X, PvalForm W hI A := by sorry

alias «Formalism».«L2».«SG».«Pf».«KernelOfEmbedding».«pvalForm_exists'» := P2M_Formalism_L2_SG_Pf_KernelOfEmbedding_pvalForm_exists__e3acb27ebbbc
