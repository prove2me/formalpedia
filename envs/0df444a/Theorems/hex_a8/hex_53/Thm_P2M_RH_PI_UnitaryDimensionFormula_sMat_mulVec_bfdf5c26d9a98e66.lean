-- Prove2me | Theorems.hex_a8.hex_53.Thm_P2M_RH_PI_UnitaryDimensionFormula_sMat_mulVec_bfdf5c26d9a98e66
-- name    : P2M_RH_PI_UnitaryDimensionFormula_sMat_mulVec_bfdf5c26d9a98e66
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:46:30.975396+00:00
-- url     : https://prove2.me/theorems/a853428f-cf9a-5149-ae2e-40b5c08485fe
-- title:
--   P2 M RH PI Unitary Dimension Formula s Mat mul Vec bfdf5c26d9a98e66: P2 M RH PI Unitary Dimension Formula s Mat mul Vec bfdf5c26d9a98e66
-- statement:
--   The P2 M RH PI Unitary Dimension Formula s Mat mul Vec bfdf5c26d9a98e66 construction uses the P2 M RH PI Unitary Dimension Formula s Mat mul Vec bfdf5c26d9a98e66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxKLevi.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxKLevi.lean#L27-L36

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_8a.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DualBetaReferenceCongruence
import Definitions.hex_10.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxKLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {A : Type} [CommRing A] (σ : A →+* A) {n k : ℕ} (J : Matrix (Fin n) (Fin n) A)

theorem P2M_RH_PI_UnitaryDimensionFormula_sMat_mulVec_bfdf5c26d9a98e66 (b bs : Fin k → Fin n → A) (C D : Matrix (Fin k) (Fin k) A) (y : Fin n → A) :
    sMat σ J b bs C D *ᵥ y = y + ∑ i, ∑ j, (((C - 1) i j * Formalism.UG.hform σ J (bs j) y) • b i +
      ((D - 1) i j * Formalism.UG.hform σ J (b j) y) • bs i) := by sorry

alias «PI».«UnitaryDimensionFormula».«sMat_mulVec» := P2M_RH_PI_UnitaryDimensionFormula_sMat_mulVec_bfdf5c26d9a98e66
