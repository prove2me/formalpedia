-- Prove2me | Theorems.hex_b8.hex_9c.Thm_PI_UnitaryDimensionFormula_NormCutK_reference_repr_mem_lattice
-- name    : PI.UnitaryDimensionFormula.NormCutK.reference_repr_mem_lattice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:08:28.029952+00:00
-- url     : https://prove2.me/theorems/b89c38f7-4f3c-5f40-8532-abe8be3af10b
-- title:
--   Norm Cut K: reference repr mem lattice
-- statement:
--   The Norm Cut K construction uses the reference repr mem lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/ReferenceReprMemLattice.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/ReferenceReprMemLattice.lean#L38-L49

import Mathlib
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Definitions.hex_46.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_ReferenceReprMemLattice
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting PI.UnitaryDimensionFormula.unitaryCongruence Matrix
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.NormCutK
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem PI.UnitaryDimensionFormula.NormCutK.reference_repr_mem_lattice {v : VA X.B.I} (hv : v ∈ X.B.I.Lf) : repr0 X v ∈ X.B.I.Lf := by sorry
