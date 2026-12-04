-- Prove2me | Theorems.hex_cb.hex_f7.Thm_GlobalTheory_OnePlaceFock_sgn_cases
-- name    : GlobalTheory.OnePlaceFock.sgn_cases
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:44:41.875416+00:00
-- url     : https://prove2.me/theorems/cbf798fd-93f0-5e38-8cac-8af1141ac923
-- title:
--   One Place Fock: sgn cases
-- statement:
--   The One Place Fock construction uses the sgn cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsAtOneRealPlaceOverVacuum.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsAtOneRealPlaceOverVacuum.lean#L42-L46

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

theorem GlobalTheory.OnePlaceFock.sgn_cases {n : ℕ} (ε : Fin n → Bool) (a : Fin n) : sgn ε a = 1 ∨ sgn ε a = -1 := by sorry
