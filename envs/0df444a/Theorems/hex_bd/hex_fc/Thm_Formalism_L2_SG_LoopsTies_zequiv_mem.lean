-- Prove2me | Theorems.hex_bd.hex_fc.Thm_Formalism_L2_SG_LoopsTies_zequiv_mem
-- name    : Formalism.L2.SG.LoopsTies.zequiv_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:34:09.72462+00:00
-- url     : https://prove2.me/theorems/bdfc3b87-e72d-5b41-bbb7-9d8f75d69378
-- title:
--   Loops Ties: zequiv mem
-- statement:
--   The Loops Ties construction uses the zequiv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LoopsTies.lean#L86-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LoopsTies.lean#L86-L110

import Mathlib
import Definitions.hex_02.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsFinal
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_d3.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_ProdMaxGzInvLe
import Definitions.hex_ab.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsEv
import Definitions.hex_ae.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormChainLemmas
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_a3.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfDetProduct
import Definitions.hex_ad.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsTies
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
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf Formalism.L2.SG.LoopsFinal Formalism.L2.SG.NGCut.LeadingMinorIntegrality
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsTies
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.SG.LoopsTies.zequiv_mem {Z Z₂ : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E} (hZ : ZEquiv Z Z₂)
    (hm : ∀ c d : Fin (D.R.rS + 1), ∃ o ∈ dI D ^ ((D.R.rS - (c : ℕ)) + (D.R.rS - (d : ℕ))), (o : D.host.E) = Z c d)
    (a b : Fin (D.R.rS + 1)) :
    ∃ o ∈ dI D ^ ((D.R.rS - (a : ℕ)) + (D.R.rS - (b : ℕ))), (o : D.host.E) = Z₂ a b := by sorry
