-- Prove2me | Theorems.hex_8a.hex_45.Thm_GlobalTheory_Unf_Model_semiMeas_ne_zero
-- name    : GlobalTheory.Unf.Model.semiMeas_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:56:12.974466+00:00
-- url     : https://prove2.me/theorems/8a45ec2e-b314-5ceb-a96d-855ed66f9290
-- title:
--   Model: semi Meas ne zero
-- statement:
--   The Model construction uses the semi Meas ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TraceInverseGramConjSmulEq.lean#L125-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TraceInverseGramConjSmulEq.lean#L125-L134

import Mathlib
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_cc.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TraceInverseGramConjSmulEq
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
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.Model
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule
variable {ρ : ℕ} {B : BesLev D ρ} {L' : HSp D} {ζ' : Fin L'.rank → D.host.E} (l : Link B L' ζ')

theorem GlobalTheory.Unf.Model.semiMeas_ne_zero {G H : Type} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H] [MeasurableMul₂ G]
    (N : Subgroup G) (s : H →* G) (hs : Measurable s) (μ : Measure H) (ν : Measure N) [SFinite ν] (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    semiMeas N s μ ν ≠ 0 := by sorry
