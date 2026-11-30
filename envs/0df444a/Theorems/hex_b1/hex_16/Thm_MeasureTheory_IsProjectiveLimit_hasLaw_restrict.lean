-- Prove2me | Theorems.hex_b1.hex_16.Thm_MeasureTheory_IsProjectiveLimit_hasLaw_restrict
-- name    : MeasureTheory.IsProjectiveLimit.hasLaw_restrict
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:43:50.563993+00:00
-- url     : https://prove2.me/theorems/b1168378-42d3-47e8-b719-bf7cc6705307
-- title:
--   Measure Theory Is Projective Limit: has Law restrict
-- statement:
--   The source theorem `MeasureTheory.IsProjectiveLimit.hasLaw_restrict` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L192-L196

import Definitions.hex_96.hex_26.Def_BrownianMotion_Auxiliary_MeasureTheory_F000_BM8fd8dc52
import Definitions.hex_25.hex_9d.Def_BrownianMotion_Auxiliary_MeasureTheory_F001_BM8fd8dc52
import Definitions.hex_7d.hex_6d.Def_BrownianMotion_P2MCompat_Mathlib_MeasureTheory_Constructions_KolmogorovExtension_F001
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.NNReal.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Pre-Brownian motion as a projective limit

-/


open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal

namespace L2

variable {ι : Type*} [Finite ι]
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/- In an `L2` space, the matrix of intersections of pairs of sets is positive semi-definite. -/

end L2

open ProbabilityTheory

variable {ι : Type*} {d : ℕ}

variable [DecidableEq ι]

theorem MeasureTheory.IsProjectiveLimit.hasLaw_restrict {ι : Type*} {X : ι → Type*}
    {mX : ∀ i, MeasurableSpace (X i)} {μ : Measure (Π i, X i)}
    {P : (I : Finset ι) → Measure (Π i : I, X i)} (h : IsProjectiveLimit μ P) {I : Finset ι} :
    HasLaw I.restrict (P I) μ := by sorry
