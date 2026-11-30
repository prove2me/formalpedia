-- Prove2me | Theorems.hex_62.hex_1f.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_omp_omp
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.brS_omp_omp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:53:42.246004+00:00
-- url     : https://prove2.me/theorems/621f450d-adb0-565c-b052-95991d8c8160
-- title:
--   Normal Vector Pairings: br S omp omp
-- statement:
--   The Normal Vector Pairings construction uses the br S omp omp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PairingOmegaPrimeZ.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PairingOmegaPrimeZ.lean#L102-L107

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

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.brS_omp_omp : brS S (omp F F') (omp F F') = -T' * (Dl F F' r * star (Dl F F' r)) := by sorry
