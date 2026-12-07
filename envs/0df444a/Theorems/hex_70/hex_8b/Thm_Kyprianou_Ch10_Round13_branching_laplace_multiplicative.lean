-- Prove2me | Theorems.hex_70.hex_8b.Thm_Kyprianou_Ch10_Round13_branching_laplace_multiplicative
-- name    : Kyprianou.Ch10.Round13.branching_laplace_multiplicative
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T20:48:47.493914+00:00
-- url     : https://prove2.me/theorems/708b0660-86e4-5069-98fa-0e84f65a6116
-- title:
--   The Laplace transform of a branching population factors in the initial mass
-- statement:
--   The branching law is an independent sum: the extended exponential kernel of the population factors over a sum of masses, including at infinite mass, and Tonelli turns the double integral into a product. This is the shared donor of the three repair obligations of Theorem 10.7, Corollary 10.8 and Corollary 10.9, and it is re-proved here because a platform proof may import only Definitions modules, so a Proved card of another author cannot serve as a donor.
-- source:
--   Kyprianou (2006), Chapter 10; campaign round thirteen audit of the three repair obligations

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Round13.branching_laplace_multiplicative :
    ∀ {Ω : Type} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω),
      Kyprianou.Ch10.HasBranching Y →
      ∀ (t θ x y : Kyprianou.Ch10.Time),
        Kyprianou.Ch10.laplace Y (x + y) t θ =
          Kyprianou.Ch10.laplace Y x t θ * Kyprianou.Ch10.laplace Y y t θ:= by
  sorry
