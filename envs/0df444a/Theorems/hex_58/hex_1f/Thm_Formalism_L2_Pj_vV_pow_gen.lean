-- Prove2me | Theorems.hex_58.hex_1f.Thm_Formalism_L2_Pj_vV_pow_gen
-- name    : Formalism.L2.Pj.vV_pow_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:33:53.437444+00:00
-- url     : https://prove2.me/theorems/581f5f5d-b970-46d5-aaef-a6d1dc1ef09d
-- title:
--   Pj: v V pow gen
-- statement:
--   The Pj construction uses the v V pow gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SecPtOrd.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SecPtOrd.lean#L48-L54

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_1a.hex_21.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism Formalism.L2 Formalism.L2.Pj
variable {V F : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field F] [Algebra V F]
  [IsFractionRing V F]

theorem Formalism.L2.Pj.vV_pow_gen {x : F} (hx : x ≠ 0) (k : ℕ) : vV V (x ^ k) = k * vV V x := by sorry
