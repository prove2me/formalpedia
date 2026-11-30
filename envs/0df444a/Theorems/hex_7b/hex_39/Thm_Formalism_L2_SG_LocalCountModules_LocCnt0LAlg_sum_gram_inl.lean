-- Prove2me | Theorems.hex_7b.hex_39.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_sum_gram_inl
-- name    : Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.sum_gram_inl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:20:26.309265+00:00
-- url     : https://prove2.me/theorems/7b392f10-8465-5361-a79a-515d56e08e69
-- title:
--   Loc Cnt0 LAlg: sum gram inl
-- statement:
--   The Loc Cnt0 LAlg construction uses the sum gram inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/SumGramInr.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/SumGramInr.lean#L11-L24

import Definitions.hex_3a.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgInj
import Definitions.hex_c8.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_SumGramInr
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
variable {E : Type} [CommRing E] (cj : E →+* E) {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.sum_gram_inl (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : E) (c : Ix r → E)
    (j : Fin (r + 1)) :
    ∑ i, c i * gramC cj Z T T' i (Sum.inl j) =
      (∑ b, Z j b * c (Sum.inr b)) - (if j = Fin.last r then T * c (Sum.inl (Fin.last r)) else 0) := by sorry
