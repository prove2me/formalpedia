-- Prove2me | Theorems.hex_7b.hex_ae.Thm_PositivityTheory_jumpWindows_WeilJacquetShalikaLaw_sd_eq
-- name    : PositivityTheory.jumpWindows.WeilJacquetShalikaLaw.sd_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:07:37.831869+00:00
-- url     : https://prove2.me/theorems/7baeeaba-10bf-5f52-a58e-d74d559c51e4
-- title:
--   Weil Jacquet Shalika Law: sd eq
-- statement:
--   The Weil Jacquet Shalika Law construction uses the sd eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/WeilJacquetShalikaLaw.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/WeilJacquetShalikaLaw.lean#L47-L50

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_0d.hex_5b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
import Definitions.hex_be.hex_0b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WeilJacquetShalikaLaw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.WeilJacquetShalikaLaw
variable {F : Type} [Field F] {a : ℕ}

theorem PositivityTheory.jumpWindows.WeilJacquetShalikaLaw.sd_eq (M : Matrix (Fin a) (Fin a) F) :
    GroundTheory.Automorphic.Whittaker.superdiagSum M = ∑ p : Fin a × Fin a with (p.2 : ℕ) = p.1 + 1, M p.1 p.2 := by sorry
