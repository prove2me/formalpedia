-- Prove2me | Theorems.hex_6b.hex_ab.Thm_GroundTheory_Arith_Abelian_TateCharpoly_degBilin_one
-- name    : GroundTheory.Arith.Abelian.TateCharpoly.degBilin_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:04:39.060209+00:00
-- url     : https://prove2.me/theorems/6bab0437-aa54-5761-ab17-4aa12e5d2a9e
-- title:
--   Tate Charpoly: deg Bilin one
-- statement:
--   The Tate Charpoly construction uses the deg Bilin one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L218-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L218-L219

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open TateCharpoly
variable {E : WeierstrassCurve F} [E.IsElliptic] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
variable {ℓ}
open GroundTheory.Arith.Abelian.TateCharpoly

theorem GroundTheory.Arith.Abelian.TateCharpoly.degBilin_one (a : isogEnd E) : degBilin a 1 = 1 + homDeg a - homDeg (1 - a) := by sorry
