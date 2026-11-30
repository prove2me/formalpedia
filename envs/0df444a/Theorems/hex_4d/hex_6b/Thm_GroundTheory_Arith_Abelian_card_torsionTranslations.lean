-- Prove2me | Theorems.hex_4d.hex_6b.Thm_GroundTheory_Arith_Abelian_card_torsionTranslations
-- name    : GroundTheory.Arith.Abelian.card_torsionTranslations
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:12:53.85878+00:00
-- url     : https://prove2.me/theorems/4d6b32ab-0e30-5832-85ee-79999339ca94
-- title:
--   Abelian: card torsion Translations
-- statement:
--   The Abelian construction uses the card torsion Translations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilFixedField.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilFixedField.lean#L50-L61

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]

theorem GroundTheory.Arith.Abelian.card_torsionTranslations {n : ℤ} (hn : (n : F) ≠ 0) (hn0 : n ≠ 0) :
    Nat.card (torsionTranslations W hn0) = n.natAbs ^ 2 := by sorry
