-- Prove2me | Theorems.hex_6e.hex_eb.Thm_GlobalTheory_OnePlaceFock_frame_inv
-- name    : GlobalTheory.OnePlaceFock.frame_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:08:22.451579+00:00
-- url     : https://prove2.me/theorems/6eebbea0-a42a-5efb-9dc9-5d4dc7ed748d
-- title:
--   One Place Fock: frame inv
-- statement:
--   The One Place Fock construction uses the frame inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsAtOneRealPlaceOverVacuum.lean#L55-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsAtOneRealPlaceOverVacuum.lean#L55-L68

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Definitions.hex_e5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAtOneRealPlaceOverVacuum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OnePlaceFock
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix Complex
open GlobalTheory.Chain GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars GlobalTheory.VacuumFockLaws
open GlobalTheory.Ker (ipO)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.ArchRec (IsFrameOf Mn)
open scoped Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.OnePlaceFock.frame_inv {n : ℕ} {G s fr : Mn n} {ε : Fin n → Bool} (h : IsFrameOf G s ε fr) :
    IsUnit (fr⁻¹).det ∧ s * fr⁻¹ = fr⁻¹ * diagonal (fun a => (sgn ε a : ℂ)) ∧
      (fr⁻¹)ᴴ * G * fr⁻¹ = diagonal fun a => (sgn ε a : ℂ) := by sorry
