-- Prove2me | Theorems.hex_c8.hex_76.Thm_GroundTheory_Global_homConst_vcHom_mul_inv
-- name    : GroundTheory.Global.homConst_vcHom_mul_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:57:50.767617+00:00
-- url     : https://prove2.me/theorems/c8765569-d448-53a5-8ced-b27a09173576
-- title:
--   Global: hom Const vc Hom mul inv
-- statement:
--   The Global construction uses the hom Const vc Hom mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityHom.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityHom.lean#L170-L172

import Mathlib
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
import Definitions.hex_9c.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Endomorphisms
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open WeierstrassCurve GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point)
noncomputable section
open GroundTheory GroundTheory.Global
universe u
open Elliptic
variable {F F' : Type u} [Field F] [Field F'] [IsAlgClosed F] [IsAlgClosed F'] [DecidableEq F]
  [DecidableEq F']
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Global.homConst_vcHom_mul_inv (C : VariableChange F) (h : C • E = E') :
    homConst E' E (vcHom C⁻¹ (inv_smul_eq_of_smul_eq C h)) * homConst E E' (vcHom C h) = 1 := by sorry
