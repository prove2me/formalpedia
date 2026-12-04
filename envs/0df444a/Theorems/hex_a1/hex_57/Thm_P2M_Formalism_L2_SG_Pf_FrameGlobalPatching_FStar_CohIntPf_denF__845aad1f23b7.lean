-- Prove2me | Theorems.hex_a1.hex_57.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_CohIntPf_denF__845aad1f23b7
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_CohIntPf_denF__845aad1f23b7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:13:17.811478+00:00
-- url     : https://prove2.me/theorems/a157f6af-8e9d-593f-a79e-8d3a2106e761
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Coh Int Pf den F  845aad1f23b7: P2 M Formalism L2 SG Pf Frame Global Patching FStar Coh Int Pf den F  845aad1f23b7
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Coh Int Pf den F  845aad1f23b7 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Coh Int Pf den F  845aad1f23b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarCohPfE.lean#L24-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarCohPfE.lean#L24-L53

import Mathlib
import Definitions.hex_ed.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPfD
import Definitions.hex_42.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_EmbeddingIntegerAlgebraMap
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_cd.hex_88.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDenominatorSecond
import Definitions.hex_0c.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPfE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching IsDedekindDomain ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open CohCut
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.CohIntPf
variable {D : Formalism.BasicNotions.D7}

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_CohIntPf_denF__845aad1f23b7 (x : D.host.E) :
    ∃ d : 𝓞 D.host.F, d ≠ 0 ∧ IsIntegral ℤ (algebraMap D.host.F D.host.E (d : D.host.F) * x) := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«CohIntPf».«denF'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_CohIntPf_denF__845aad1f23b7
