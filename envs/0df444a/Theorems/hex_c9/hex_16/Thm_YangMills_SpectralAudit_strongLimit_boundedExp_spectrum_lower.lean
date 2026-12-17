-- Prove2me | Theorems.hex_c9.hex_16.Thm_YangMills_SpectralAudit_strongLimit_boundedExp_spectrum_lower
-- name    : YangMills.SpectralAudit.strongLimit_boundedExp_spectrum_lower
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:55:26.181224+00:00
-- url     : https://prove2.me/theorems/c916ef6c-dd28-5c3c-a9ff-f8c5633b9a24
-- title:
--   Strong limits of exponential contractions bound the spectra of bounded self-adjoint operators
-- statement:
--   Let $A$ be a bounded self-adjoint continuous linear operator on a complete complex Hilbert space, and let $\tau>0$. Over a nontrivial filter, let $S_j$ be contractions converging strongly to $B_\\tau$, evaluated at $A$, and suppose
--
--   $$
--   \lVert S_jx\rVert\\le e^{-\tau m}\lVert x\rVert
--   $$
--   for every $j$ and vector $x$. Then $m\\le x$ for every $x\\in\\sigma_{\\mathbb R}(A)$. The proof specializes the already-Proved strong-limit contraction theorem to the identity map before applying the one-time CFC equivalence. This does not assert existence of a physical vacuum, an unbounded Hamiltonian generator, a Wilson limit, or a Yang-Mills mass-gap estimate. It is a bounded-sector transport theorem.
-- source:
--   New local theorem in `results/yang-mills-readable-proof/lean/StrongLimitCFC.lean`, exact source SHA-256 159ec134b1adcc7db0cb66992263f86150dd8508c5a55005d0e11d482ada2ca3; independently compiled locally with the named CFC Mathlib dependency and standard axioms only. The wrapped helper theorem comes from SpectralFunctionalCalculus.lean, not from an upstream repository specification.

import Definitions.hex_2a.hex_fc.Def_BoundedExp_Defs
import Theorems.hex_2e.hex_3e.Thm_YangMills_SpectralAudit_strongLimit_vacuum_bound
import Theorems.hex_72.hex_a4.Thm_YangMills_SpectralAudit_boundedExp_norm_le_iff_spectrum_lower

open Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem YangMills.SpectralAudit.strongLimit_boundedExp_spectrum_lower [CompleteSpace H]
    {ι : Type*} {l : Filter ι} [NeBot l]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) {τ m : ℝ} (hτ : 0 < τ)
    (S : ι → H →L[ℂ] H)
    (hScontract : ∀ j x, ‖S j x‖ ≤ ‖x‖)
    (hS : ∀ x, Tendsto (fun j => S j x) l (𝓝 (boundedExp A τ x)))
    (hgap : ∀ j x, ‖S j x‖ ≤ Real.exp (-τ * m) * ‖x‖) :
    ∀ x ∈ spectrum ℝ A, m ≤ x := by sorry
