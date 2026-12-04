-- Prove2me | Theorems.hex_85.hex_d1.Thm_GroundTheory_Arith_Abelian_det_endTate
-- name    : GroundTheory.Arith.Abelian.det_endTate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:04:38.265957+00:00
-- url     : https://prove2.me/theorems/85d11475-9f17-5e96-8f36-0a6ce6bed81a
-- title:
--   Abelian: det end Tate
-- statement:
--   The Abelian construction uses the det end Tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L112-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L112-L207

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

theorem GroundTheory.Arith.Abelian.det_endTate (hℓF : (ℓ : F) ≠ 0) (a : isogEnd E) :
    LinearMap.det (endTate ℓ a) = ((homDeg a : ℤ) : ℤ_[ℓ]) := by sorry
