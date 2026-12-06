-- Prove2me | Theorems.hex_a1.hex_47.Thm_PositivityTheory_ThKR_Join_joinTri_of
-- name    : PositivityTheory.ThKR.Join.joinTri_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:28:20.015487+00:00
-- url     : https://prove2.me/theorems/a14736a2-c29e-56dc-b588-ef6ed814ec1d
-- title:
--   Join: join Tri of
-- statement:
--   The Join construction uses the join Tri of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/JoinTriOf.lean#L77-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/JoinTriOf.lean#L77-L113

import Definitions.hex_3c.hex_16.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_FockSecondActionMatrixUnitEq
import Definitions.hex_e2.hex_78.Def_Development_WeilBound_ThetaLifts_Reductions_LocalPoly
import Definitions.hex_da.hex_93.Def_Development_WeilBound_ThetaLifts_Reductions_TensJoin
import Definitions.hex_f4.hex_b1.Def_Development_WeilBound_ThetaLifts_Reductions_JoinDef
import Definitions.hex_38.hex_5e.Def_Development_WeilBound_ThetaLifts_Reductions_JoinTriOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Join
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.ThK PiTensorProduct
open PositivityTheory.ThKF.Unit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKR.Join.joinTri_of (hF : FockEx) (hP : PolRange) (h1 : LieFirst) (h2 : LieSecond) : JoinTri := by sorry
