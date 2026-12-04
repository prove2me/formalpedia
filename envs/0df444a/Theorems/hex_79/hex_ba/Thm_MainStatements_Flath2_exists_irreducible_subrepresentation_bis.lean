-- Prove2me | Theorems.hex_79.hex_ba.Thm_MainStatements_Flath2_exists_irreducible_subrepresentation_bis
-- name    : MainStatements.Flath2.exists_irreducible_subrepresentation_bis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:14:33.50184+00:00
-- url     : https://prove2.me/theorems/79ba38d2-1992-5662-960f-5e668e16fa4c
-- title:
--   Flath2: exists irreducible subrepresentation bis
-- statement:
--   The Flath2 construction uses the exists irreducible subrepresentation bis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FlatHermitianReps/ExistsIrreducibleSubrepresentationBis.lean#L134-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FlatHermitianReps/ExistsIrreducibleSubrepresentationBis.lean#L134-L241

import Mathlib
import Definitions.hex_53.hex_7f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_IrredSt
import Definitions.hex_c8.hex_b2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_ExistsIrreducibleSubrepresentationBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.PRep (IsAdmissible)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped InnerProductSpace
noncomputable section
open MainStatements MainStatements.Flath2
variable {G : Type} [Group G] [TopologicalSpace G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ρ : G →* (H →L[ℂ] H)}

theorem MainStatements.Flath2.exists_irreducible_subrepresentation_bis (hρ : IsUnitaryRep ρ) {a Q : H →L[ℂ] H}
    (ha : ∀ S : H →L[ℂ] H, (∀ g, S * ρ g = ρ g * S) → S * a = a * S) (hQ : ∀ g, Q * ρ g = ρ g * Q)
    (hc : IsCompactOperator (a * Q)) (h0 : a * Q ≠ 0) : ∃ W, IsIrredSubrep ρ W := by sorry
