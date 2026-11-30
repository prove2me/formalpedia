-- Prove2me | Theorems.hex_cf.hex_fa.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_phi_inl
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.phi_inl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:46:08.689397+00:00
-- url     : https://prove2.me/theorems/cffa53fa-18a6-535c-9428-e340a5f290eb
-- title:
--   Theta Mbe0 GWork: phi inl
-- statement:
--   The Theta Mbe0 GWork construction uses the phi inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/GamConIff.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/GamConIff.lean#L13-L15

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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.phi_inl (h : ScHyp O cj qi T T' α) (Y : Ix r → O) (b : Fin (r + 1)) :
    ((scPhi h Y (Sum.inl b) : O) : E) = (Y (Sum.inl b) : E) := by sorry
