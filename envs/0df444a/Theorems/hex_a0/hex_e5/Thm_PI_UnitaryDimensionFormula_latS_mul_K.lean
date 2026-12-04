-- Prove2me | Theorems.hex_a0.hex_e5.Thm_PI_UnitaryDimensionFormula_latS_mul_K
-- name    : PI.UnitaryDimensionFormula.latS_mul_K
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:07:46.008964+00:00
-- url     : https://prove2.me/theorems/a0e55ce4-7d5b-5456-a1fb-4d666ebbc3f1
-- title:
--   Unitary Dimension Formula: lat S mul K
-- statement:
--   The Unitary Dimension Formula construction uses the lat S mul K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IndexGe.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IndexGe.lean#L46-L58

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Definitions.hex_04.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IndexGe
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

theorem PI.UnitaryDimensionFormula.latS_mul_K {u : D.what₂.Word} (h : X.B.I.Gf) (s : Hfin X u) (hs : cj X u s ∈ X.B.I.Kset) :
    latS X u (h * (s : X.B.I.Gf)) = latS X u h := by sorry
