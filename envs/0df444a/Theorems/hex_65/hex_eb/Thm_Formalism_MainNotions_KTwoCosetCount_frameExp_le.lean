-- Prove2me | Theorems.hex_65.hex_eb.Thm_Formalism_MainNotions_KTwoCosetCount_frameExp_le
-- name    : Formalism.MainNotions.KTwoCosetCount.frameExp_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:48:46.453514+00:00
-- url     : https://prove2.me/theorems/65ebc333-465e-5656-aa93-0e0a72ae0cb1
-- title:
--   KTwo Coset Count: frame Exp le
-- statement:
--   The KTwo Coset Count construction uses the frame Exp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorCosetSumOfLatticeIndexHypOfTieOK.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorCosetSumOfLatticeIndexHypOfTieOK.lean#L15-L22

import Definitions.hex_72.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoCosetCount
import Definitions.hex_18.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorCosetSumOfLatticeIndexHypOfTieOK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KTwoCosetCount
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.KTwoCosetCount.frameExp_le {r l : ℕ} (hl : l ≤ r) : frameExp r l ≤ r * r := by sorry
