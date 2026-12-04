-- Prove2me | Theorems.hex_9b.hex_a8.Thm_PI_UnitaryDimensionFormula_kset_inv
-- name    : PI.UnitaryDimensionFormula.kset_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:08:25.563845+00:00
-- url     : https://prove2.me/theorems/9ba83eca-a8db-51d0-bf2d-c5cd2e1881ed
-- title:
--   Unitary Dimension Formula: kset inv
-- statement:
--   The Unitary Dimension Formula construction uses the kset inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IndexGe.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IndexGe.lean#L36-L38

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Definitions.hex_04.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IndexGe
import Theorems.hex_55.hex_a9.Thm_Formalism_L2_SG_PoincareInHH_Cut_kset_inv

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.MainNotions.S.Cnt
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}

theorem PI.UnitaryDimensionFormula.kset_inv {m : X.B.I.Gf} (hm : m ∈ X.B.I.Kset) : m⁻¹ ∈ X.B.I.Kset := by sorry
