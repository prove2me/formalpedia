-- Prove2me | Theorems.hex_9d.hex_ee.Thm_GroundTheory_Arith_Abelian_charpoly_endTate
-- name    : GroundTheory.Arith.Abelian.charpoly_endTate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:04:39.059133+00:00
-- url     : https://prove2.me/theorems/9dee7e15-c318-5b74-808f-1c894f2905f7
-- title:
--   Abelian: charpoly end Tate
-- statement:
--   The Abelian construction uses the charpoly end Tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L247-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L247-L254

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

theorem GroundTheory.Arith.Abelian.charpoly_endTate [hℓF : Fact ((ℓ : F) ≠ 0)] (a : isogEnd E) :
    (endTate ℓ a).charpoly =
      X ^ 2 - C ((degBilin a 1 : ℤ) : ℤ_[ℓ]) * X + C ((homDeg a : ℤ) : ℤ_[ℓ]) := by sorry
