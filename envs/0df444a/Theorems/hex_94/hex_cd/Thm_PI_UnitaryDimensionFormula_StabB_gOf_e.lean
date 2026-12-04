-- Prove2me | Theorems.hex_94.hex_cd.Thm_PI_UnitaryDimensionFormula_StabB_gOf_e
-- name    : PI.UnitaryDimensionFormula.StabB.gOf_e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:08:22.896829+00:00
-- url     : https://prove2.me/theorems/94cd266e-4161-5c73-875c-65bef08711bb
-- title:
--   Stab B: g Of e
-- statement:
--   The Stab B construction uses the g Of e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/StabBoundHolds.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/StabBoundHolds.lean#L121-L123

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_fc.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_StabBoundHolds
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.StabB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)

theorem PI.UnitaryDimensionFormula.StabB.gOf_e (u : D.what₂.Word) (η : Hfin X u) (hη : η ∈ (iotaF X u).range) (a : Fin D.R.rS) :
    gOf X (matOf X (η : X.B.I.Gf)) (X.eX a) = X.eX a := by sorry
