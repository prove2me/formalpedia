-- Prove2me | Theorems.hex_bb.hex_f5.Thm_PI_UnitaryDimensionFormula_gam1_eq_prod_card_div_cardU
-- name    : PI.UnitaryDimensionFormula.gam1_eq_prod_card_div_cardU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:08:29.448994+00:00
-- url     : https://prove2.me/theorems/bbf5888c-4aa9-59e2-ae97-a046581303b2
-- title:
--   Unitary Dimension Formula: gam1 eq prod card div card U
-- statement:
--   The Unitary Dimension Formula construction uses the gam1 eq prod card div card U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/GammaOneEqProd.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/GammaOneEqProd.lean#L16-L26

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_f6.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_GammaOneEqProd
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.MainNotions.S.Cnt
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}

theorem PI.UnitaryDimensionFormula.gam1_eq_prod_card_div_cardU (TR : TypedRed X) :
    Gam1 TR = ∏ v, ((Fintype.card (GL (Fin D.R.k) (TR.Fq v)) : ℝ) /
        (Formalism.L2.SG.GGMirabolic.cardU (TR.Fq v) D.R.k : ℝ)) := by sorry
