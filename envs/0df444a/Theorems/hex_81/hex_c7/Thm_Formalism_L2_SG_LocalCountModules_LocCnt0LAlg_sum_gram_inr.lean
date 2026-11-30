-- Prove2me | Theorems.hex_81.hex_c7.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_sum_gram_inr
-- name    : Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.sum_gram_inr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:20:27.643288+00:00
-- url     : https://prove2.me/theorems/81c79019-d6f5-5d73-a733-1c069c37de0e
-- title:
--   Loc Cnt0 LAlg: sum gram inr
-- statement:
--   The Loc Cnt0 LAlg construction uses the sum gram inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/SumGramInr.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/SumGramInr.lean#L26-L38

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

theorem Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.sum_gram_inr (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : E) (c : Ix r → E)
    (j : Fin (r + 1)) :
    ∑ i, c i * gramC cj Z T T' i (Sum.inr j) =
      (∑ a, cj (Z a j) * c (Sum.inl a)) - (if j = Fin.last r then T' * c (Sum.inr (Fin.last r)) else 0) := by sorry
