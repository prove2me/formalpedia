-- Prove2me | Theorems.hex_58.hex_ce.Thm_PI_UnitaryDimensionFormula_cj_good
-- name    : PI.UnitaryDimensionFormula.cj_good
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:03:06.936318+00:00
-- url     : https://prove2.me/theorems/58ce8b7b-13ef-5cc2-a69c-a571b802837b
-- title:
--   Unitary Dimension Formula: cj good
-- statement:
--   The Unitary Dimension Formula construction uses the cj good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxKHom.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxKHom.lean#L15-L23

import Mathlib
import Definitions.hex_04.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IndexGe
import Definitions.hex_33.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_UnitriangularReductionOfMemLevel
import Definitions.hex_7b.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxKHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.MainNotions.S.Cnt
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryDimensionFormula.cj_good {D : D7} {X : HidaSetting D} (u : D.what₂.Word) (s : Hfin X u) (hs : cj X u s ∈ X.B.I.Kset) :
    NormCutK.Good X (cj X u s) := by sorry
