-- Prove2me | Theorems.hex_82.hex_37.Thm_P2M_RH_PI_UnitaryDimensionFormula_hrow_dot_e744459fcfc66feb
-- name    : P2M_RH_PI_UnitaryDimensionFormula_hrow_dot_e744459fcfc66feb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:46:35.054525+00:00
-- url     : https://prove2.me/theorems/8237b8f8-6af9-5e88-8416-abfbd7074f75
-- title:
--   P2 M RH PI Unitary Dimension Formula hrow dot e744459fcfc66feb: P2 M RH PI Unitary Dimension Formula hrow dot e744459fcfc66feb
-- statement:
--   The P2 M RH PI Unitary Dimension Formula hrow dot e744459fcfc66feb construction uses the P2 M RH PI Unitary Dimension Formula hrow dot e744459fcfc66feb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxKLevi.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxKLevi.lean#L18-L20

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

theorem P2M_RH_PI_UnitaryDimensionFormula_hrow_dot_e744459fcfc66feb (x y : Fin n → A) : hrow σ J x ⬝ᵥ y = Formalism.UG.hform σ J x y := by sorry

alias «PI».«UnitaryDimensionFormula».«hrow_dot» := P2M_RH_PI_UnitaryDimensionFormula_hrow_dot_e744459fcfc66feb
