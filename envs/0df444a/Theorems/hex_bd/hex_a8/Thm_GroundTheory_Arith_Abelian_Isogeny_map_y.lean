-- Prove2me | Theorems.hex_bd.hex_a8.Thm_GroundTheory_Arith_Abelian_Isogeny_map_y
-- name    : GroundTheory.Arith.Abelian.Isogeny.map_y
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:09:28.666304+00:00
-- url     : https://prove2.me/theorems/bda87b9c-da2a-5abd-b467-afb6397cc246
-- title:
--   Isogeny: map y
-- statement:
--   The Isogeny construction uses the map y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChange.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChange.lean#L89-L94

import Mathlib
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F')
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]

theorem GroundTheory.Arith.Abelian.Isogeny.map_y (φ : Isogeny E E') : (φ.map σ).y = ffMap σ E φ.y := by sorry
