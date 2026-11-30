-- Prove2me | Theorems.hex_5c.hex_c3.Thm_IntegerLattice_bounded_search_section_invariants
-- name    : IntegerLattice.bounded_search_section_invariants
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T20:44:08.029521+00:00
-- url     : https://prove2.me/theorems/5cc36cb4-2b1f-4052-8718-3f176be282fb
-- title:
--   Feasibility-preserving transitions for bounded affine lattice sections
-- statement:
--   The root section of a bounded integer-feasibility problem satisfies the geometric and binary height invariants. In any valid section, a lattice-basis program satisfying the ellipsoid branch specification determines an integer query. Every valid strict separating answer produces a finite list of valid children, preserves the existence of an integer witness in both directions, and strictly decreases the sum of the search potentials. This includes one-dimensional bisection and separators that vanish on the current affine span.
-- source:
--   T. Koana and S. Kumabe, High-Multiplicity Bin Packing is FPT, Lemma 5; formal decomposition of bounded integer feasibility in the separation-oracle model. https://arxiv.org/abs/2609.16923

import Definitions.hex_20.hex_b9.Def_IntegerLattice_BoundedSearchSections

namespace IntegerLattice

theorem bounded_search_section_invariants : IntegerSectionSearch.Invariants := by sorry

end IntegerLattice
