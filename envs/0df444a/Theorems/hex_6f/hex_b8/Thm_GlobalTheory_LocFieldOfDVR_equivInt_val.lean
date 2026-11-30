-- Prove2me | Theorems.hex_6f.hex_b8.Thm_GlobalTheory_LocFieldOfDVR_equivInt_val
-- name    : GlobalTheory.LocFieldOfDVR.equivInt_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:19:45.091047+00:00
-- url     : https://prove2.me/theorems/6fb800f3-9b37-4925-93bd-d6ea7acff0f1
-- title:
--   Loc Field Of DVR: equiv Int val
-- statement:
--   The Loc Field Of DVR construction uses the equiv Int val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsNonarchimedeanLocalField.lean#L42-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsNonarchimedeanLocalField.lean#L42-L42

import Mathlib
import Definitions.hex_5a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_db.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsNonarchimedeanLocalField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL GlobalTheory.IndefiniteRowSideFullHecke.FrameCoefficientData GlobalTheory.NonGenericCompare
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LocFieldOfDVR
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology
open scoped WithZero
variable (o F : Type) [CommRing o] [IsDomain o] [IsDiscreteValuationRing o] [Field F] [Algebra o F]
  [IsFractionRing o F]

theorem GlobalTheory.LocFieldOfDVR.equivInt_val (a : o) : ((equivInt o F a : (val o F).integer) : F) = algebraMap o F a := by sorry

attribute [defeq] GlobalTheory.LocFieldOfDVR.equivInt_val
