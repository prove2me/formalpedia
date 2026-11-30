-- Prove2me | Theorems.hex_c5.hex_ff.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_psiD_inj
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.psiD_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:44:18.695855+00:00
-- url     : https://prove2.me/theorems/c5ff0b23-20c1-56bc-85c7-518e8362a36b
-- title:
--   Theta Mbe0 GWork: psi D inj
-- statement:
--   The Theta Mbe0 GWork construction uses the psi D inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/GamConIff.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/GamConIff.lean#L34-L42

import Definitions.hex_e7.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScPhiSymmApply
import Definitions.hex_d7.hex_f4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_GamConIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {E : Type} [CommRing E] {O : Subring E} {cj : E →+* E} {qi : E} {r : ℕ} {T T' α : E}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.psiD_inj (h : ScHyp O cj qi T T' α) : Function.Injective (psiD α cj) := by sorry
