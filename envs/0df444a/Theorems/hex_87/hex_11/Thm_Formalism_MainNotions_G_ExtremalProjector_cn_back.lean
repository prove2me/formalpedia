-- Prove2me | Theorems.hex_87.hex_11.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_back
-- name    : Formalism.MainNotions.G.ExtremalProjector.cn_back
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:35:44.900436+00:00
-- url     : https://prove2.me/theorems/8711c555-90f6-57e1-97a3-f41ae055d812
-- title:
--   Extremal Projector: cn back
-- statement:
--   The Extremal Projector construction uses the cn back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnNODrop.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnNODrop.lean#L63-L69

import Definitions.hex_01.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_IdxOfAppendSecond
import Definitions.hex_92.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNODrop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}

theorem Formalism.MainNotions.G.ExtremalProjector.cn_back {j : ℕ} {l : List (Fin n × Fin n)} (h : NO n j l) :
    ∃ l' R, Steps n l (l' ++ R) ∧ NO n (j + 1) l' := by sorry
