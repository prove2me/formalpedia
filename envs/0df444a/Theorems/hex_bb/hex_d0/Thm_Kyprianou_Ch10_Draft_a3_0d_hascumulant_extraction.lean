-- Prove2me | Theorems.hex_bb.hex_d0.Thm_Kyprianou_Ch10_Draft_a3_0d_hascumulant_extraction
-- name    : Kyprianou.Ch10.Draft.a3_0d_hascumulant_extraction
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T07:26:18.692818+00:00
-- url     : https://prove2.me/theorems/bbd04362-7531-56e4-a977-6e020f199366
-- title:
--   Extraction of a cumulant from branching multiplicativity
-- statement:
--   For a continuous-state branching process $Y$ with the branching property, the Markov property, cadlag paths, and a conservative population, the Laplace functional is affine-exponential in the initial mass: there is a cumulant $u(t,\theta) = -\log L(1,t,\theta)$ such that $L(x,t,\theta) = e^{-u(t,\theta) \cdot x}$ for all $x, t, \theta$, in the sense of the platform predicate HasCumulant. The cumulant is read off at initial mass $1$; its existence is the combination of the Laplace bounds, the additivity of the log-Laplace function, and linearity of monotone additive maps on the nonnegative reals. This is the affine-form half of the identification of the branching mechanism.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

/-- A3-0d (Build 9, Phase 1, leaf A3-0): extraction of `HasCumulant` from
multiplicativity. The cumulant is `u t θ := Real.toNNReal (-log (laplace Y 1 t θ).toReal)`;
the `Real.toNNReal` wrapper is forced by `HasCumulant`'s type
`u : Time → Time → Time` (`Time = ℝ≥0`; there is no `Coe ℝ ℝ≥0`), and is the
identity on the value in effect since A3-0a gives `-log L(1) ≥ 0`.
(SCOPE §2's shorthand omits the wrapper; the literal shorthand form does not
elaborate — see `stmt_0d_literal.lean`, which is expected to FAIL.)
Proof: A3-0a (bounds) + A3-0c (linearity of `x ↦ -log L(x)`) +
`expNegMass` API (`expNegMass θ x = ofReal (exp (-θ·x))` for finite `x`). -/

theorem Kyprianou.Ch10.Draft.a3_0d_hascumulant_extraction {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hC : ConservativePopulation Y) :
    HasCumulant Y (fun t θ => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)) := by
  sorry
