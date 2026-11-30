-- Prove2me | Theorems.hex_c8.hex_0f.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_mem_headCols_iff
-- name    : Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.mem_headCols_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:39:32.953482+00:00
-- url     : https://prove2.me/theorems/c80f6a62-c4d0-571a-bbd0-727be04c602f
-- title:
--   Loc Cnt0 LAlg: mem head Cols iff
-- statement:
--   The Loc Cnt0 LAlg construction uses the mem head Cols iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/MemHeadColsIff.lean#L51-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/MemHeadColsIff.lean#L51-L64

import Definitions.hex_b3.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_FormCOfRel
import Definitions.hex_3f.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_MemHeadColsIff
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

theorem Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.mem_headCols_iff {R : Type} [CommRing R] (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (k : Fin (r + 1) → R) :
    k ∈ headCols Z ↔ ∃ w : Fin (r + 1) → R, w (Fin.last r) = 0 ∧ k = Z.mulVec w := by sorry
