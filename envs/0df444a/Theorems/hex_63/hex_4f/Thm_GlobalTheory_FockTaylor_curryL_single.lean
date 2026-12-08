-- Prove2me | Theorems.hex_63.hex_4f.Thm_GlobalTheory_FockTaylor_curryL_single
-- name    : GlobalTheory.FockTaylor.curryL_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:25:03.66167+00:00
-- url     : https://prove2.me/theorems/634f9132-61d3-5a79-a738-088b76787a5c
-- title:
--   Fock Taylor: curry L single
-- statement:
--   The Fock Taylor construction uses the curry L single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumTaylorSeriesDerivAtOriginCoordinateSpace.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumTaylorSeriesDerivAtOriginCoordinateSpace.lean#L19-L23

import Mathlib
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_0c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumTaylorCoordinateSpaceEntire
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_79.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NormPderivIterLeOfAnalyticAt
import Definitions.hex_51.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTaylorSeriesDerivAtOriginCoordinateSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
open GlobalTheory GlobalTheory.FockTaylor

theorem GlobalTheory.FockTaylor.curryL_single {ι : Type} [DecidableEq ι] {a b : ℕ} (k : DVar ι a b) :
    curryL ι a b (Pi.single k 1) = Formalism.L2.Ker.coordX k := by sorry
