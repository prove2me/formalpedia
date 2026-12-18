-- Prove2me | Theorems.hex_77.hex_a6.Thm_QMAQCMASpecForr_theorem_6_2
-- name    : QMAQCMASpecForr.theorem_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:52:51.708336+00:00
-- url     : https://prove2.me/theorems/77a6986b-6f4f-5025-a444-0daf20e722f9
-- title:
--   Theorem 6.2 (corrected: Δ ⊂ S → Δ ⊆ S) (p. 31): a QCMA algorithm for spectral Forrelation yields a witness-free U-only sampler
-- statement:
--   Let $\mathcal A$ be a quantum query algorithm with a $q$-bit classical witness that makes $t$ queries to $\mathcal O_S$ and $t$ to $\mathcal O_U$ and decides spectral Forrelation on size-$n$ instances (Section 6: completeness $2/3$ on pairs at least $59/100$-spectrally Forrelated, soundness $1/3$ on pairs at most $57/100$). The algorithm $\mathsf{CumulativeSampler}^U$ built from $\mathcal A$ and $v$ (which makes $0$ queries to $S$ and $vt$ queries to $U$) produces $v$ distinct samples from $S$ with probability at least $2^{-q}\big(\frac1{36t^2}\big)^v$ (26) for every yes instance $(S,U)$ such that $(\Delta,U)$ is a no instance for all $\Delta\subseteq S$ with $|\Delta|\le v$. Theorem 1.2 of the introduction is an informal restatement.
--
--   Differences from the source:
--   - reading: 'There exists a query algorithm CumulativeSampler' stated after 'Let (S, U) be …' → the explicit CumulativeSampler built from A and v, chosen before (S, U); reason: the next paragraph (p. 31): 'the same sampler is producing samples … for every yes instance'; read literally the sampler could hard-code v points of S
--   - correction: for all subsets Delta ⊂ S with |Delta| <= v → for all Delta ⊆ S with |Delta| <= v; reason: evidence: Section 5.3 defines ⊆ for multisets and Lemma 6.1 uses ⊆; under the proper-subset reading the theorem is false: S = {x}, |U| >= 0.59 * 2^n, v = 2 makes (S, U) a yes instance whose only proper subset ∅ gives a no instance (Remark 5.9), yet no sampler outputs 2 distinct points of S
--   - reading: a t-query algorithm with q-bit classical witness solving spectral Forrelation → t queries to O_S and t to O_U (numS A = numU A = t) with completeness 2/3 on pairs SF >= 59/100 and soundness 1/3 on pairs SF <= 57/100 for all size-n pairs (SolvesSF); reason: the standing assumption of Section 6 (pp. 28-29)
--   - encoding: 'Sampler makes t queries to U and none to S' / 'CumulativeSampler makes 0 queries to S, vt queries to U' → structural: samplerDist and cumSamplerSuccess are defined from A, U, w and Delta only, and each Sampler run executes A only up to an S-query, i.e. at most its t U-queries; reason: the query counts are properties of the explicit algorithm
--   - encoding: 'the alphabetically first symbol not in Delta' → the string of least lexicographic index (bit 0 most significant); reason: Section 5.1 identifies {0,1}^n with [N] in lexicographic order
--   - encoding: quantum query algorithm over a fixed universal gate set on qubits (Definitions 5.1-5.2), output qubit measured → arbitrary unitaries V_0..V_T on C^{{0,1} x {0,1}^n x W} for a finite workspace W, interleaved with labelled phase-oracle gates; the output qubit is the query bit b; reason: p. 23 places no restriction on the interleaved unitaries; a finite workspace embeds into qubits; measuring a fixed qubit is the same up to a swap
--   - encoding: oracles S, U : {0,1}^n -> {0,1} → their sets of 1-inputs (Finset); reason: Remark 5.8
-- source:
--   arXiv:2511.09551v2, Theorem 6.2, p. 31

import Mathlib
import Definitions.hex_61.hex_ef.Def_QMAQCMASpecForr_QueryModel

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Theorem 6.2 (Good samplers from QCMA algorithms)** (arXiv:2511.09551v2, p. 31). Let `A` be a
quantum query algorithm with a `q`-bit classical witness that makes `t` queries to `𝒪_S` and `t`
to `𝒪_U` and solves spectral Forrelation on size-`n` instances (Section 6). The witness-free
`CumulativeSampler^U` built from `A` (it makes no query to `S` and `v·t` queries to `U`) produces
`v` distinct samples from `S` with probability at least `2^{−q}(1/(36t²))^v` (26) on every yes
instance `(S, U)` such that `(Δ, U)` is a no instance for all `Δ ⊆ S` with `|Δ| ≤ v`. -/
theorem theorem_6_2 (n q t v : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc]
    [Inhabited Anc] (A : QAlg n ((Fin q → Bool) × Anc)) (hS : numS A = t) (hU : numU A = t)
    (hA : SolvesSF A) (S U : Finset (Cube n)) (hyes : (59 : ℝ) / 100 ≤ SF S U)
    (hno : ∀ Δ : Finset (Cube n), Δ ⊆ S → Δ.card ≤ v → SF Δ U ≤ (57 : ℝ) / 100) :
    (1 / (2 : ℝ) ^ q) * (1 / (36 * (t : ℝ) ^ 2)) ^ v ≤ cumSamplerSuccess A v S U := by sorry

end QMAQCMASpecForr
