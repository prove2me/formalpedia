-- Prove2me | Theorems.hex_69.hex_0a.Thm_GroundTheory_Automorphic_SchurOrthogonality_character_eq_sum
-- name    : GroundTheory.Automorphic.SchurOrthogonality.character_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:18:48.13982+00:00
-- url     : https://prove2.me/theorems/690a1183-febf-47b5-8d48-d6d46d7c2172
-- title:
--   Schur Orthogonality: character eq sum
-- statement:
--   The Schur Orthogonality construction uses the character eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactModCentre.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactModCentre.lean#L109-L113

import Mathlib
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Definitions.hex_2e.hex_9e.Def_GroundTheory_AutomorphicForms_CompactModCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate Module
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
variable [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {Z : Subgroup G} [Z.Normal]
variable [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)] {ν : Measure (G ⧸ Z)}
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GroundTheory.Automorphic.SchurOrthogonality.character_eq_sum {ι : Type*} [Fintype ι] (π : Representation ℂ G V) (b : Module.Basis ι ℂ V)
    (g : G) : character π g = ∑ i, b.coord i (π g (b i)) := by sorry
