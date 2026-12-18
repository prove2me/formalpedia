-- Prove2me | Theorems.hex_7e.hex_d6.Thm_GlobalTheory_RowChain_allTheta_downPure
-- name    : GlobalTheory.RowChain.allTheta_downPure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:59:50.284971+00:00
-- url     : https://prove2.me/theorems/7ed6aa08-713a-59f8-a88e-51401dc317f7
-- title:
--   Row Chain: all Theta down Pure
-- statement:
--   The Row Chain construction uses the all Theta down Pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IterationAndLinearityCuspidal.lean#L189-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IterationAndLinearityCuspidal.lean#L189-L193

import Mathlib
import Definitions.hex_40.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QEqColPer
import Definitions.hex_b7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainDownEqLiftAlongPath
import Definitions.hex_52.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankOneLessEqTopBesselLevelPeriod
import Definitions.hex_41.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalVectorsRowAndColumnPaths
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedFiniteTensorOfRepresentingOppositePath
import Definitions.hex_4f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankConvergesColumn
import Definitions.hex_28.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridVertexMeasureEqOfSameNormalisation
import Definitions.hex_c2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaFunctionFockVectorRightwardArrow
import Definitions.hex_f6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ErrorExponentStatement
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselColumnScalarFunctionContinuousLeftInvariant
import Definitions.hex_99.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColconSplitFamAppend
import Definitions.hex_4c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftTOppTens
import Definitions.hex_cb.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevJGridSuccIndep
import Definitions.hex_1a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIteratedInvariantIntegralLinearAndCongr
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsClosedOfLocallyCompactSpace
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IterationAndLinearityCuspidal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.Links Formalism.L2.DIV GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowChain
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.FlipRun
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil) (M : Vol G) (t : T)

theorem GlobalTheory.RowChain.allTheta_downPure (ρ : RealMatch W) (e : AE D) (φ d : SchDown G t)
    (h : ∀ j : Fin D.R.m, IsLocVec W (.mu t D.R.m j) e (ρ.vT D.R.m j) (φ j) (d j)) (P : PolDown G) :
    AllTheta G W t (downPure W t P d) := by sorry
