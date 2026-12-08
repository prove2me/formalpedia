-- Prove2me | Theorems.hex_91.hex_18.Thm_ThermalShadow_theorem_1
-- name    : ThermalShadow.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:31.416906+00:00
-- url     : https://prove2.me/theorems/911838ad-eac8-5d28-8b91-15eba39e3be4
-- title:
--   Theorem 1 — $M$ thermal expectations from $O(\log(M/\delta)/\varepsilon^2)$ Gibbs samples, $\tilde O(M/\varepsilon^2)$ block-encodings, $\tilde O(\beta M/\varepsilon^2)$ time; online, nonadaptive
-- statement:
--   There are absolute constants $C>0$ and $\kappa$ with the following property. Let $\mathbb C^\iota$ be a nonzero finite-dimensional system, $a$ a block-encoding size, $M\ge1$, $\varepsilon>0$, $\delta\in(0,1)$, $\beta\ge0$ and $\Lambda\ge0$, and let $L=\log(2+M+\beta+\Lambda+1/\varepsilon+1/\delta)$.
--
--   There is an online, nonadaptive, single-copy black-box algorithm, fixed before $H$ and the observables. It uses
--   * at most $C\log(2M/\delta)/\varepsilon^2$ copies of the Gibbs state,
--   * at most $C(M/\varepsilon^2)L^\kappa$ block-encoding uses, and
--   * at most $C(\beta M/\varepsilon^2)L^\kappa$ Hamiltonian-simulation time.
--
--   Let $H$ be any Hermitian matrix with $\|H\|\le\Lambda$, accessed through controlled $e^{iHt}$. Let $A_1,\dots,A_M$ be any Hermitian observables with $\|A_m\|\le1$, accessed through $a$-qubit unitary block-encodings. Given independent copies of $\rho_\beta=e^{-\beta H}/\operatorname{Tr}e^{-\beta H}$, with probability at least $1-\delta$ it outputs estimates $\hat a_m$ with $|\hat a_m-\operatorname{Tr}[\rho_\beta A_m]|\le\varepsilon$ for all $m$ simultaneously.
--
--   The algorithm has the following structure.
--   * Online: the operations for $A_m$ use only its block-encoding and precede those for $A_{m+1}$, and $\hat a_m$ depends only on outcomes up to $A_m$.
--   * Nonadaptive: no operation depends on an earlier outcome.
--   * Single-copy: every operation acts on a single copy of $\rho_\beta$.
--
--   Differences from the source:
--   - reading: Õ(T) = O(T·Polylog(T + M + β + ‖H‖ + 1/ε + 1/δ)) and O/Θ with unspecified constants → absolute constants C, κ (and c₁, c₂) quantified before every parameter; Õ(T) read as C·T·log(2 + M + β + Λ + 1/ε + 1/δ)^κ; reason: the paper's Õ definition (p. 4) with a known norm bound Λ ≥ ‖H‖ in place of ‖H‖; T is polynomial in the listed parameters, so dropping it from the log changes only C and κ
--   - reading: S = O(log(M/δ)/ε²) → S ≤ C log(2M/δ)/ε²; reason: a literal uniform bound C log(M/δ)/ε² tends to 0 at M = 1, δ → 1, while with no copy the answer is a fixed number, wrong for some H when ε < 1; Figure 2 (p. 8) uses 5 ln(2M/δ)/ε², and the two agree up to constants when M/δ ≥ 2
--   - reading: black-box access to copies of ρ_β, controlled e^{±iHt} and block-encodings of the A_i → the algorithm is fixed knowing only ι, a, M, ε, δ, β and a norm bound Λ ≥ ‖H‖; H enters only through controlled e^{iHt} (cost |t|), A_m only through U_m (cost 1 per use); free gates cannot depend on H or A; success is over the Born-rule law of its outcomes; reason: access model, p. 4; without it the claim is trivial (the answers Tr[ρ_β A_i] could be hard-coded); Lemma 1's w needs a bound on β‖H‖
--   - encoding: online, nonadaptive, single copy at a time → the algorithm class ShadowAlg (per-copy sequences of single-copy instruments, column m using only U_m, fixed circuits) plus IsOnline (the estimate for A_m depends only on columns ≤ m); reason: these are the three structural clauses; existence in the class gives the clauses
--   - generalization: an n-qubit system (dimension 2^n) → any finite index type ι (nonempty where the statement needs it); reason: the proof never uses the tensor-product structure; ι = {0,1}^n is the printed case
--   - encoding: an n-qubit Hilbert space → Nonempty ι; reason: an n-qubit space is nonzero; at dimension 0 every probability is 0
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Theorem 1, p. 4

import Mathlib
import Definitions.hex_52.hex_07.Def_ThermalShadow_ShadowAlg

/-!
# Theorem 1 — measuring many observables with very few samples of Gibbs states

Chen, Gilyén, arXiv:2603.16845v2, Theorem 1, p. 4.

**Constants.** There are absolute constants `C > 0` and `κ`, fixed before every parameter.

**Parameters.** Fix
* a system `ℂ^ι` (any nonzero finite dimension; `n` qubits is `ι = {0,1}^n`),
* a block-encoding size `a`,
* `M ≥ 1`, `ε > 0`, `δ ∈ (0, 1)`, `β ≥ 0`, and
* a norm bound `Λ ≥ 0` given to the algorithm.

Write `L = log(2 + M + β + Λ + 1/ε + 1/δ)`.

**Algorithm.** There is a single online, nonadaptive, single-copy black-box algorithm (a
`ShadowAlg`). It is fixed before `H` and the observables, and knows only these parameters. It
uses
* at most `C log(2M/δ)/ε²` copies of the Gibbs state (`S = O(log(M/δ)/ε²)`),
* at most `C (M/ε²) L^κ` block-encoding uses (`b = Õ(M/ε²)`), and
* at most `C (βM/ε²) L^κ` Hamiltonian-simulation time (`t = Õ(βM/ε²)`).

**Guarantee.** Let `H` be any Hermitian matrix with `‖H‖ ≤ Λ`. Let `A_1, …, A_M` be any Hermitian
observables with `‖A_m‖ ≤ 1`, each given by an `a`-qubit unitary block-encoding `U_m`. The copies
are of `ρ_β = e^{−βH}/Tr e^{−βH}`. Then, with probability at least `1 − δ`, all its estimates
satisfy `|est_m − Tr[ρ_β A_m]| ≤ ε` simultaneously. The probability is over the Born-rule law of
its outcomes.

**Structure.**
* The algorithm processes the observables online: the operations for `A_m` use only `U_m` and
  precede those for `A_{m+1}`, and the estimate for `A_m` depends only on the outcomes of columns
  `≤ m`.
* Its circuits are fixed in advance and do not depend on any outcome (nonadaptive).
* Each instrument acts on a single copy.
-/

namespace ThermalShadow

open Matrix

/-- **Theorem 1** (arXiv:2603.16845v2, p. 4). -/
theorem theorem_1 :
    ∃ C : ℝ, ∃ κ : ℕ, 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (a M : ℕ) (ε δ β Λ : ℝ),
      1 ≤ M → 0 < ε → 0 < δ → δ < 1 → 0 ≤ β → 0 ≤ Λ →
      ∃ alg : ShadowAlg ι a M,
        alg.IsOnline ∧
        (alg.S : ℝ) ≤ C * Real.log (2 * M / δ) / ε ^ 2 ∧
        (alg.totalBEUses : ℝ) ≤
          C * (M / ε ^ 2) * Real.log (2 + M + β + Λ + 1 / ε + 1 / δ) ^ κ ∧
        alg.totalHamTime ≤
          C * (β * M / ε ^ 2) * Real.log (2 + M + β + Λ + 1 / ε + 1 / δ) ^ κ ∧
        ∀ (H : Matrix ι ι ℂ) (A : Fin M → Matrix ι ι ℂ)
          (U : Fin M → Matrix (Qb a × ι) (Qb a × ι) ℂ),
          H.IsHermitian → opNorm H ≤ Λ →
          (∀ m, (A m).IsHermitian ∧ opNorm (A m) ≤ 1 ∧ IsBlockEncoding (U m) (A m)) →
          1 - δ ≤ alg.successProb (gibbs β H) H U A ε := by sorry

end ThermalShadow
