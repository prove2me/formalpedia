-- Prove2me | Theorems.hex_c6.hex_a2.Thm_GroundTheory_Global_isogenyPullback_add
-- name    : GroundTheory.Global.isogenyPullback_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:15.674558+00:00
-- url     : https://prove2.me/theorems/c6a2a160-39e6-591c-8545-2afc4b1a5db8
-- title:
--   Global: isogeny Pullback add
-- statement:
--   The Global construction uses the isogeny Pullback add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Differential.lean#L497-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Differential.lean#L497-L501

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

theorem GroundTheory.Global.isogenyPullback_add {φ ψ χ : Isogeny E E'} (h : χ.1 = φ.1 + ψ.1) :
    isogenyPullback χ (invariantDifferential E') =
      isogenyPullback φ (invariantDifferential E') + isogenyPullback ψ (invariantDifferential E') := by sorry
