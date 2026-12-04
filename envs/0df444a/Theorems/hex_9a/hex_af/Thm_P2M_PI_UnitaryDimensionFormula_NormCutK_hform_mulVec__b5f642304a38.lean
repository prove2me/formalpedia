-- Prove2me | Theorems.hex_9a.hex_af.Thm_P2M_PI_UnitaryDimensionFormula_NormCutK_hform_mulVec__b5f642304a38
-- name    : P2M_PI_UnitaryDimensionFormula_NormCutK_hform_mulVec__b5f642304a38
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:08:39.007866+00:00
-- url     : https://prove2.me/theorems/9aafe2bd-a943-5a1e-9b6b-3fc129f91daf
-- title:
--   P2 M PI Unitary Dimension Formula Norm Cut K hform mul Vec  b5f642304a38: P2 M PI Unitary Dimension Formula Norm Cut K hform mul Vec  b5f642304a38
-- statement:
--   The P2 M PI Unitary Dimension Formula Norm Cut K hform mul Vec  b5f642304a38 construction uses the P2 M PI Unitary Dimension Formula Norm Cut K hform mul Vec  b5f642304a38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/MemMLOfInAt.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/MemMLOfInAt.lean#L19-L30

import Mathlib
import Definitions.hex_46.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_ReferenceReprMemLattice
import Definitions.hex_8a.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DualBetaReferenceCongruence
import Definitions.hex_69.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_MemMLOfInAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  PI.UnitaryDimensionFormula.unitaryCongruence
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.NormCutK
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem P2M_PI_UnitaryDimensionFormula_NormCutK_hform_mulVec__b5f642304a38 {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (σ : A →+* A)
    (J M : Matrix n n A) (hM : Formalism.UG.cT σ M * J * M = J) (x y : n → A) :
    Formalism.UG.hform σ J (M *ᵥ x) (M *ᵥ y) = Formalism.UG.hform σ J x y := by sorry

alias «PI».«UnitaryDimensionFormula».«NormCutK».«hform_mulVec'» := P2M_PI_UnitaryDimensionFormula_NormCutK_hform_mulVec__b5f642304a38
