-- Prove2me | Theorems.hex_c3.hex_6f.Thm_Formalism_MainNotions_J_pSq_le_ptB
-- name    : Formalism.MainNotions.J.pSq_le_ptB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:09:52.453952+00:00
-- url     : https://prove2.me/theorems/c36ff835-26e7-5d9a-8789-1ea4761ce012
-- title:
--   J: p Sq le pt B
-- statement:
--   The J construction uses the p Sq le pt B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLk.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLk.lean#L19-L23

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV NumberField
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.pSq_le_ptB (D : D7) (u : D.what₂.Word) (h6 : Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 D u) (h : (D.fm u).PRat) (s : D.what₂.LL →+* ℂ) :
    Formalism.MainNotions.LocalQuadraticParts.pSq D u h s ≤ Formalism.MainNotions.product_first_zeroth_parts.ptB D u := by sorry
