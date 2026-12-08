-- Prove2me | Theorems.hex_c5.hex_04.Thm_BrickworkShadows_lemma_3
-- name    : BrickworkShadows.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:46:56.343431+00:00
-- url     : https://prove2.me/theorems/c5044497-334b-5069-9192-b80526e0169e
-- title:
--   Lemma 3 — BW frame operator diagonal, $(v|S|v)=t_{pb}(n)/(10\sqrt3)^n$ or $15^{-|\tilde v|}\prod_l t_{ob}(2l+2)/(2\sqrt5)^{2l+2}$ (corrected: open boundary, $v$ trivial on qubits $1$, $n$)
-- statement:
--   Let $S$ be the frame operator of one round of a two-local Haar brickwork circuit on $n=2M$ qubits with periodic or open boundary conditions in the second layer. Then $S$ is diagonal in the Pauli basis ($(u|S|v)=0$ for $u\neq v$), and $(v|S|v)=t_{pb}(n)/(10\sqrt3)^n$ if $\mathrm{part}_{BW}(v)=(n/2)$ (periodic), while otherwise $(v|S|v)=15^{-|\tilde v|}\prod_{l\in\mathrm{part}_{BW}(v)}t_{ob}(2l+2)/(2\sqrt5)^{2l+2}$ (Eq. (14)), the product running over the parts with multiplicity; for open boundary conditions the second case is stated for $v$ acting trivially on qubits $1$ and $n$.
--
--   Differences from the source:
--   - correction: open boundary conditions: the formula for every v ∈ F₂^{2n} → open boundary conditions: only v with wt(v)₁ = wt(v)_n = 0 (hypothesis β = periodic ∨ (wt v (firstQ M) = false ∧ wt v (lastQ M) = false)); reason: the printed open-boundary value is false when W(v) acts on qubit 1 or n, which the first layer scrambles but ṽ ignores: n = 4, W(v) = 1⊗1⊗1⊗X has ṽ = (0,0), printed value 1 (empty product), true value 1/5 (Monte Carlo 0.2013 with Haar bricks); excluded cases: open boundary with v supported on qubit 1 or n; the periodic case is unchanged (DISPROOF.md)
--   - reading: frame operator with effects E_{i,U} = U†|i⟩⟨i|U (Eq. (5)) → effects E_{i,U} = U|i⟩⟨i|U† with U = L_shift·L_align (the paper's D U₂ D† U₁), as in Eq. (17); reason: the paper evaluates (u|S|v) with Eq. (17), which uses U|i⟩⟨i|U†; with the literal Eq. (5) the periodic formula fails (n = 4, W(v) = 1⊗1⊗X⊗X gives 0.104, not Σ_pb(4) = 0.0528)
--   - encoding: n even, qubits 1,…,n (1-based), brick i of the second layer on (2i, 2i+1), n+1 ≡ 1 → n = 2M with [NeZero M], qubits Fin (2M) (0-based), brick j on (2j+1, (2j+2) mod 2M); part_BW(v) a Multiset ℕ; reason: Lean conventions; the same circuits and labels (the paper calls the order of part_BW(v) non-unique)
--   - encoding: independent Haar random two-qubit unitaries, E_U the expectation over the circuit → independent bricks with the published Haar probability measure haarU on U(4) (product measure brickMeasure), E_U a Bochner integral; frame elements are complex numbers, equated to real values; reason: Lean convention; the integrands are polynomial in the gate entries, hence integrable, and the values are real
-- source:
--   arXiv:2211.09835v2, Lemma 3, p. 7

import Mathlib
import Definitions.hex_99.hex_18.Def_BrickworkShadows_FrameOperator
import Definitions.hex_b4.hex_19.Def_BrickworkShadows_SupportedBricks
import Definitions.hex_30.hex_5b.Def_BrickworkShadows_TwoCopyTraces

namespace BrickworkShadows

/-- arXiv:2211.09835v2, Lemma 3, p. 7 (corrected: open boundary for `v` trivial on qubits 1 and `n`).
For one round of a two-local Haar brickwork circuit on `n = 2M` qubits with periodic or open
boundary conditions in the second layer, the frame operator is diagonal in the Pauli basis, and
`(v|S|v) = t_pb(n)/(10√3)^n` if `part_BW(v) = (n/2)`, and
`(v|S|v) = 15^{−|ṽ|} ∏_{l ∈ part_BW(v)} t_ob(2l+2)/(2√5)^{2l+2}` otherwise (Eq. (14)); for open
boundary conditions the second case is stated for `v` with `wt(v)₁ = wt(v)_n = 0` (0-based qubits
`0` and `2M − 1` here). `tOB (l + 1) = t_ob(2l + 2)`; the product runs over `part_BW(v)` with
multiplicity. -/
theorem lemma_3 (M : ℕ) [NeZero M] (β : Boundary) :
    (∀ u v : PauliLabel (2 * M), u ≠ v → bwFrameElem haarU4 β M u v = 0) ∧
    (∀ v : PauliLabel (2 * M), β = .periodic → partBW β M v = {M} →
      bwFrameElem haarU4 β M v v = tPB M / (((10 * Real.sqrt 3 : ℝ) : ℂ)) ^ (2 * M)) ∧
    (∀ v : PauliLabel (2 * M), ¬ (β = .periodic ∧ partBW β M v = {M}) →
      (β = .periodic ∨ (wt v (firstQ M) = false ∧ wt v (lastQ M) = false)) →
      bwFrameElem haarU4 β M v v =
        1 / (15 : ℂ) ^ numSupported β M v *
          ((partBW β M v).map fun l =>
            tOB (l + 1) / (((2 * Real.sqrt 5 : ℝ) : ℂ)) ^ (2 * l + 2)).prod) := by sorry

end BrickworkShadows
