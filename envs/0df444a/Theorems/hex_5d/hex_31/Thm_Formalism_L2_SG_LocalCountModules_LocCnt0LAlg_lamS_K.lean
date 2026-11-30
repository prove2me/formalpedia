-- Prove2me | Theorems.hex_5d.hex_31.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamS_K
-- name    : Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.lamS_K
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:58:27.59005+00:00
-- url     : https://prove2.me/theorems/5d316c27-bdc7-576c-baae-ee990fb9634e
-- title:
--   Loc Cnt0 LAlg: lam S K
-- statement:
--   The Loc Cnt0 LAlg construction uses the lam S K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/LamSMulVec.lean#L56-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/LamSMulVec.lean#L56-L90

import Definitions.hex_b8.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_DetSmulMk
import Definitions.hex_d8.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LamSMulVec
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.lamS_K (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (hO : ∀ x ∈ O, cj x ∈ O)
    (hu : IsUnit (Z.map O.subtype).det) (k : Fin (r + 1) → O)
    (hk : k ∈ headCols (cjT O cj hO Z)) : lamS O cj Z k = 0 := by sorry
