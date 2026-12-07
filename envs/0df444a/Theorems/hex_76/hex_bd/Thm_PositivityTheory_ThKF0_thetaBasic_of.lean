-- Prove2me | Theorems.hex_76.hex_bd.Thm_PositivityTheory_ThKF0_thetaBasic_of
-- name    : PositivityTheory.ThKF0.thetaBasic_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:32:46.241072+00:00
-- url     : https://prove2.me/theorems/76bd7fef-189d-5dc0-a1ae-a5cf5e9bc16c
-- title:
--   Th KF0: theta Basic of
-- statement:
--   The Th KF0 construction uses the theta Basic of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ThetaBasicOf.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ThetaBasicOf.lean#L14-L35

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a8.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibilityStatement
import Definitions.hex_ff.hex_db.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaSumInvariantRationalUnitary
import Definitions.hex_28.hex_54.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaGrow
import Definitions.hex_5c.hex_43.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaBasicOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open PositivityTheory PositivityTheory.ThKF0

theorem PositivityTheory.ThKF0.thetaBasic_of (harch : ArchBd) : GlobalTheory.ThK.ThetaBasic := by sorry
