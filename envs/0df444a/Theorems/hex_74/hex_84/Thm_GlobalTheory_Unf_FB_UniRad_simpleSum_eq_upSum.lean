-- Prove2me | Theorems.hex_74.hex_84.Thm_GlobalTheory_Unf_FB_UniRad_simpleSum_eq_upSum
-- name    : GlobalTheory.Unf.FB.UniRad.simpleSum_eq_upSum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:16:37.125724+00:00
-- url     : https://prove2.me/theorems/7484ef83-10a2-516e-87f4-70d2569995b8
-- title:
--   Uni Rad: simple Sum eq up Sum
-- statement:
--   The Uni Rad construction uses the simple Sum eq up Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagUnipotentRadicalSurjectsUnitriangularCharact.lean#L79-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagUnipotentRadicalSurjectsUnitriangularCharact.lean#L79-L91

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_aa.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnipotentRadicalSurjectsUnitriangularCharact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB GlobalTheory.Unf.FB.UniRad
variable {D : D7} {σ : ℕ} (B : BesLev D σ)

theorem GlobalTheory.Unf.FB.UniRad.simpleSum_eq_upSum {n : GA D B.V} {U : Mx D (σ + 1) (σ + 1)} (e : mt B.V n ⬝ x0 B = x0 B ⬝ U) :
    simpleSum B.d (vecB B.o B.ζ) n = upSum U := by sorry
