-- Prove2me | Theorems.hex_b0.hex_2b.Thm_GroundTheory_Global_fieldEvalRed_genY
-- name    : GroundTheory.Global.fieldEvalRed_genY
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T12:56:33.92117+00:00
-- url     : https://prove2.me/theorems/b02b93c8-0560-4374-b0d9-1d12899f00ff
-- title:
--   Global: field Eval Red gen Y
-- statement:
--   The Global construction uses the field Eval Red gen Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionLift.lean#L179-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionLift.lean#L179-L181

import Mathlib
import Definitions.hex_b6.hex_19.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionGauss
import Definitions.hex_ae.hex_11.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionLift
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
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] (W : WeierstrassCurve 𝒪)
  {Λ : Type*} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] (j : 𝒪 →+* Λ) [IsLocalHom j]
  {x y : Λ} (hxy : (W.map j).toAffine.Equation x y)
variable (hx : Function.Injective (eval₂RingHom (ResidueField.map j) (residue Λ x)))

theorem GroundTheory.Global.fieldEvalRed_genY : fieldEvalRed W j hxy hx (genY (W.map (residue 𝒪))) = residue Λ y := by sorry
