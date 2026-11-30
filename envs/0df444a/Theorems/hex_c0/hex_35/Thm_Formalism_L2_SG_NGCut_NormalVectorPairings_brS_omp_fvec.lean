-- Prove2me | Theorems.hex_c0.hex_35.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_omp_fvec
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.brS_omp_fvec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:53:41.781186+00:00
-- url     : https://prove2.me/theorems/c03588b2-44a3-579c-82ec-399df740df04
-- title:
--   Normal Vector Pairings: br S omp fvec
-- statement:
--   The Normal Vector Pairings construction uses the br S omp fvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PairingOmegaPrimeZ.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PairingOmegaPrimeZ.lean#L58-L68

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_9e.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairingOmegaPrimeZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
open Formalism.MainNotions.S Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable (F : FlagG S r T) (F' : FlagG S r T')

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.brS_omp_fvec (a : Fin (r + 1)) :
    brS S (omp F F') (F.fvec a) = if a = Fin.last r then (Zhat F F').det else 0 := by sorry
