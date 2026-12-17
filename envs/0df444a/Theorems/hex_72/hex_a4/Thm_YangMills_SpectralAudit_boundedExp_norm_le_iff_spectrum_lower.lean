-- Prove2me | Theorems.hex_72.hex_a4.Thm_YangMills_SpectralAudit_boundedExp_norm_le_iff_spectrum_lower
-- name    : YangMills.SpectralAudit.boundedExp_norm_le_iff_spectrum_lower
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:35:18.145897+00:00
-- url     : https://prove2.me/theorems/72a40129-dab6-544a-9fae-e02d16916da1
-- title:
--   One-time bounded exponential norm characterizes a lower real-spectrum bound
-- statement:
--   Let $A$ be a bounded self-adjoint operator on a complete complex Hilbert space, let $\tau>0$, and write $B_\\tau$ for the continuous-functional-calculus evaluation of $x\\mapsto e^{-\tau x}$ at $A$. For every real $m$,
--
--   $$
--   \lVert B_\\tau\rVert\\le e^{-\tau m}\\quad\\Longleftrightarrow\\quad m\\le x\\quad\\text{for all }x\\in\\sigma_{\\mathbb R}(A).
--   $$
--   The proof uses the isometric continuous functional calculus in both directions, not an eigenbasis, discreteness, compact resolvent or unbounded self-adjoint PVM construction.
-- source:
--   Direct local development `results/yang-mills-spectral/SpectralFunctionalCalculus.lean` lines 47-70, preserving the statement and proof after replacing the target identifier by `solution`. Source package SHA-256 69138ab9e3d87c19e2b5e3f720bab7f28d4d63bfe94d826b11e05c83e099472c.

import Definitions.hex_2a.hex_fc.Def_BoundedExp_Defs

open Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H]

/-- Sharp one-time spectral converse for a bounded self-adjoint operator on
an arbitrary Hilbert space.  A bound at one positive time is equivalent to
the lower spectral bound.  On a chosen nonvacuum sector this is the desired
spectral-gap converse; no discrete-spectrum or eigenvalue hypothesis is used. -/

theorem YangMills.SpectralAudit.boundedExp_norm_le_iff_spectrum_lower
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) {τ m : ℝ} (hτ : 0 < τ) :
    ‖boundedExp A τ‖ ≤ Real.exp (-τ * m) ↔
      ∀ x ∈ spectrum ℝ A, m ≤ x := by sorry
