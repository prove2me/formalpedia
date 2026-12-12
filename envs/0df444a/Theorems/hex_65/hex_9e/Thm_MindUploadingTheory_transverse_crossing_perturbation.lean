-- Prove2me | Theorems.hex_65.hex_9e.Thm_MindUploadingTheory_transverse_crossing_perturbation
-- name    : MindUploadingTheory.transverse_crossing_perturbation
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:50:37.272816+00:00
-- url     : https://prove2.me/theorems/659ec116-e412-5ca5-9ed4-e07f7e258c84
-- title:
--   A transverse crossing survives bounded voltage error
-- statement:
--   On a nonempty closed time interval, suppose the reference scalar threshold function is differentiable with derivative at least v>0, the perturbed function is continuous and uniformly within ε>0, and the reference endpoint values lie strictly below −ε and above ε. The reference has exactly one crossing, the perturbation has at least one crossing, and every perturbed crossing lies within ε/v of the reference crossing. Uniqueness of perturbed crossings and equality of spike counts are not asserted.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), D05-L1, explicit increasing-crossing interval and endpoint-margin formulation. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU ; pinned source: https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The exact selected mathematical formulation and its restrictions are reproduced in the proposal.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace MindUploadingTheory

theorem transverse_crossing_perturbation
    (f g df : ℝ → ℝ) (a b ε v : ℝ)
    (hab : a < b) (hε : 0 < ε) (hv : 0 < v)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (df t) t)
    (hslope : ∀ t ∈ Set.Icc a b, v ≤ df t)
    (hg : ContinuousOn g (Set.Icc a b))
    (hclose : ∀ t ∈ Set.Icc a b, |g t - f t| ≤ ε)
    (ha : f a < -ε) (hb : ε < f b) :
    (∃! t : ℝ, t ∈ Set.Icc a b ∧ f t = 0) ∧
    (∃ s : ℝ, s ∈ Set.Icc a b ∧ g s = 0) ∧
    (∀ t s : ℝ, t ∈ Set.Icc a b → s ∈ Set.Icc a b →
      f t = 0 → g s = 0 → |s - t| ≤ ε / v) := by sorry

end MindUploadingTheory
