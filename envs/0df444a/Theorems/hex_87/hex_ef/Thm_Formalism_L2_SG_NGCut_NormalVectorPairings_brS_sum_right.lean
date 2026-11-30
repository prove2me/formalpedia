-- Prove2me | Theorems.hex_87.hex_ef.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_sum_right
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.brS_sum_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:33:15.717129+00:00
-- url     : https://prove2.me/theorems/87ef46f0-5351-5444-991b-cb91b4995c9c
-- title:
--   Normal Vector Pairings: br S sum right
-- statement:
--   The Normal Vector Pairings construction uses the br S sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PairingOmegaPrimeZ.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PairingOmegaPrimeZ.lean#L34-L36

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

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.brS_sum_right {ι : Type*} (s : Finset ι) (c : ι → E) (x : S.V) (y : ι → S.V) :
    brS S x (∑ i ∈ s, c i • y i) = ∑ i ∈ s, star (c i) * brS S x (y i) := by sorry
