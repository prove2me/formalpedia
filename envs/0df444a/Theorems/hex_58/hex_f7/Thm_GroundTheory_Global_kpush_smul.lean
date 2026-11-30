-- Prove2me | Theorems.hex_58.hex_f7.Thm_GroundTheory_Global_kpush_smul
-- name    : GroundTheory.Global.kpush_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:52:34.381247+00:00
-- url     : https://prove2.me/theorems/58f7910e-d1c7-4629-9e95-b4f018950401
-- title:
--   Global: kpush smul
-- statement:
--   The Global construction uses the kpush smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Differential.lean#L312-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Differential.lean#L312-L318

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
variable {F : Type u} [Field F] {L L' : Type*} [Field L] [Algebra F L] [Field L'] [Algebra F L']

theorem GroundTheory.Global.kpush_smul (σ : L →ₐ[F] L') (a : L) (η : Ω[L⁄F]) :
    kpush σ (a • η) = σ a • kpush σ η := by sorry
