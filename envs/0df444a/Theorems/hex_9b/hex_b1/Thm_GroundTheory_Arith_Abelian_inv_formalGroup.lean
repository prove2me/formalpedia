-- Prove2me | Theorems.hex_9b.hex_b1.Thm_GroundTheory_Arith_Abelian_inv_formalGroup
-- name    : GroundTheory.Arith.Abelian.inv_formalGroup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:21:24.365131+00:00
-- url     : https://prove2.me/theorems/9bb1346a-bae7-49e0-b7cf-0c7f0c9b4e4a
-- title:
--   Abelian: inv formal Group
-- statement:
--   The Abelian construction uses the inv formal Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L229-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L229-L231

import Mathlib
import Definitions.hex_29.hex_5d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupLaw
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Abelian.inv_formalGroup : GroundTheory.LocalField.FormalGroup.inv (formalGroup W) = invSeries W := by sorry
