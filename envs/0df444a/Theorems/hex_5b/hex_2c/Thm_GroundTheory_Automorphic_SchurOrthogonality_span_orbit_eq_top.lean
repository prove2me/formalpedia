-- Prove2me | Theorems.hex_5b.hex_2c.Thm_GroundTheory_Automorphic_SchurOrthogonality_span_orbit_eq_top
-- name    : GroundTheory.Automorphic.SchurOrthogonality.span_orbit_eq_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:51:16.036829+00:00
-- url     : https://prove2.me/theorems/5b2cd461-2021-4ca9-b01a-e53455cf65a9
-- title:
--   Schur Orthogonality: span orbit eq top
-- statement:
--   The Schur Orthogonality construction uses the span orbit eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactModCentre.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactModCentre.lean#L18-L33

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

theorem GroundTheory.Automorphic.SchurOrthogonality.span_orbit_eq_top [π.IsIrreducible] {v : V} (hv : v ≠ 0) :
    Submodule.span ℂ (range fun g => π g v) = ⊤ := by sorry
