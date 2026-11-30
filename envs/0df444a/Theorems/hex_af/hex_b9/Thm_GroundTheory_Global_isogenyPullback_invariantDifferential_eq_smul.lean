-- Prove2me | Theorems.hex_af.hex_b9.Thm_GroundTheory_Global_isogenyPullback_invariantDifferential_eq_smul
-- name    : GroundTheory.Global.isogenyPullback_invariantDifferential_eq_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:50:45.04858+00:00
-- url     : https://prove2.me/theorems/afb9a0f2-8ee2-5d81-89a8-75b8df700f65
-- title:
--   Global: isogeny Pullback invariant Differential eq smul
-- statement:
--   The Global construction uses the isogeny Pullback invariant Differential eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Differential.lean#L493-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Differential.lean#L493-L495

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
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
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff nonsingular_iff')
universe u v
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic]
variable {E} {E' : WeierstrassCurve F} [E'.IsElliptic]

theorem GroundTheory.Global.isogenyPullback_invariantDifferential_eq_smul (φ : Isogeny E E') :
    isogenyPullback φ (invariantDifferential E') = isogCoeff φ • invariantDifferential E := by sorry
