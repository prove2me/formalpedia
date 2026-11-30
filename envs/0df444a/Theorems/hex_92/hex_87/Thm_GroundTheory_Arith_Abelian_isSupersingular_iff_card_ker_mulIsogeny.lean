-- Prove2me | Theorems.hex_92.hex_87.Thm_GroundTheory_Arith_Abelian_isSupersingular_iff_card_ker_mulIsogeny
-- name    : GroundTheory.Arith.Abelian.isSupersingular_iff_card_ker_mulIsogeny
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:04:56.727122+00:00
-- url     : https://prove2.me/theorems/92873ab5-574a-499e-8620-b679563202d3
-- title:
--   Abelian: is Supersingular iff card ker mul Isogeny
-- statement:
--   The Abelian construction uses the is Supersingular iff card ker mul Isogeny property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L216-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L216-L218

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
omit [CharP F p]

theorem GroundTheory.Arith.Abelian.isSupersingular_iff_card_ker_mulIsogeny (hn : (p : ℤ) ≠ 0) :
    IsSupersingular E p ↔ Nat.card (mulIsogeny E p hn).pointHom.ker = 1 := by sorry
