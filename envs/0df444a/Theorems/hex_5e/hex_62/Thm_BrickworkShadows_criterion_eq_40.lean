-- Prove2me | Theorems.hex_5e.hex_62.Thm_BrickworkShadows_criterion_eq_40
-- name    : BrickworkShadows.criterion_eq_40
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:40.577353+00:00
-- url     : https://prove2.me/theorems/5e62eb1a-969f-50e4-a057-d4b9a44a71d9
-- title:
--   Eq. (40) — if $|\mathrm{supp}_{LC}(v)|\ge0.8|\mathrm{part}_{BW}(v)|+1.4|\tilde v|$ then $\sigma^2_{BW}\le\sigma^2_{LC}$ (corrected: open boundary, $v$ trivial on qubits $1$, $n$)
-- statement:
--   For one round of a two-local Haar brickwork circuit on $n=2M$ qubits, periodic or open (open: $v$ acting trivially on qubits $1$ and $n$), and every Pauli label $v$: if $|\mathrm{supp}_{LC}(v)|\ge0.8|\mathrm{part}_{BW}(v)|+1.4|\tilde v|$, where $|\mathrm{part}_{BW}(v)|$ is the number of parts and $|\tilde v|$ the number of supported bricks, then $\sigma^2_{BW}\le\sigma^2_{LC}$: $1/(v|S_{BW}|v)\le1/(v|S_{LC}|v)=3^{|\mathrm{supp}_{LC}(v)|}$.
--
--   Differences from the source:
--   - correction: open boundary conditions: the formula for every v ∈ F₂^{2n} → open boundary conditions: only v with wt(v)₁ = wt(v)_n = 0 (hypothesis β = periodic ∨ (wt v (firstQ M) = false ∧ wt v (lastQ M) = false)); reason: the printed open-boundary value is false when W(v) acts on qubit 1 or n, which the first layer scrambles but ṽ ignores: n = 4, W(v) = 1⊗1⊗1⊗X has ṽ = (0,0), printed value 1 (empty product), true value 1/5 (Monte Carlo 0.2013 with Haar bricks); excluded cases: open boundary with v supported on qubit 1 or n; the periodic case is unchanged (DISPROOF.md)
--   - reading: σ²_BW ≤ σ²_LC → 0 < t ≤ s for the real frame elements s = (v|S_BW|v), t = (v|S_LC|v), and (1/3)^{|supp_LC(v)|} ≤ s; reason: Sec. 4 convention: σ²_BW = 1/(v|S_BW|v) and σ²_LC = 1/(v|S_LC|v) = 3^{|supp_LC(v)|} (variances up to first-moment terms; the true variances are at most these by Proposition 2); for positive reals 1/s ≤ 1/t iff t ≤ s, which avoids the x/0 = 0 default
--   - reading: frame operator with effects E_{i,U} = U†|i⟩⟨i|U (Eq. (5)) → effects E_{i,U} = U|i⟩⟨i|U† with U = L_shift·L_align (the paper's D U₂ D† U₁), as in Eq. (17); reason: the paper evaluates (u|S|v) with Eq. (17), which uses U|i⟩⟨i|U†; with the literal Eq. (5) the periodic formula fails (n = 4, W(v) = 1⊗1⊗X⊗X gives 0.104, not Σ_pb(4) = 0.0528)
--   - encoding: n even, qubits 1,…,n (1-based), brick i of the second layer on (2i, 2i+1), n+1 ≡ 1 → n = 2M with [NeZero M], qubits Fin (2M) (0-based), brick j on (2j+1, (2j+2) mod 2M); part_BW(v) a Multiset ℕ; reason: Lean conventions; the same circuits and labels (the paper calls the order of part_BW(v) non-unique)
--   - encoding: independent Haar random two-qubit unitaries, E_U the expectation over the circuit → independent bricks with the published Haar probability measure haarU on U(4) (product measure brickMeasure), E_U a Bochner integral; frame elements are complex numbers, equated to real values; reason: Lean convention; the integrands are polynomial in the gate entries, hence integrable, and the values are real
-- source:
--   arXiv:2211.09835v2, Sec. 4, Eq. (40), p. 11 (derivation App. D, Eq. (82), p. 24)

import Mathlib
import Definitions.hex_99.hex_18.Def_BrickworkShadows_FrameOperator
import Definitions.hex_b4.hex_19.Def_BrickworkShadows_SupportedBricks
import Definitions.hex_4d.hex_3e.Def_BrickworkShadows_Clifford

namespace BrickworkShadows

/-- arXiv:2211.09835v2, Sec. 4, Eq. (40), p. 11 (derived in App. D, Eq. (82)) (corrected: open
boundary for `v` trivial on qubits 1 and `n`). For one round of a two-local Haar brickwork circuit
on `n = 2M` qubits, periodic or open, and every Pauli label `v`: if
`|supp_LC(v)| ≥ 0.8 |part_BW(v)| + 1.4 |ṽ|`, then `σ²_BW ≤ σ²_LC`, i.e.
`1/(v|S_BW|v) ≤ 1/(v|S_LC|v) = 3^{|supp_LC(v)|}` (Sec. 4 convention: variances up to first-moment
terms); written as `0 < t ≤ s` for the real frame elements `s = (v|S_BW|v)`, `t = (v|S_LC|v)`, and
`(1/3)^{|supp_LC(v)|} ≤ s`. -/
theorem criterion_eq_40 (M : ℕ) [NeZero M] (β : Boundary) (v : PauliLabel (2 * M))
    (hedge : β = .periodic ∨ (wt v (firstQ M) = false ∧ wt v (lastQ M) = false))
    (hcrit : ((suppLC v).card : ℝ) ≥
      0.8 * (Multiset.card (partBW β M v) : ℝ) + 1.4 * (numSupported β M v : ℝ)) :
    ∃ s t : ℝ, bwFrameElem haarU4 β M v v = s ∧ lcFrameElem (2 * M) v v = t ∧
      0 < t ∧ t ≤ s ∧ (1 / 3 : ℝ) ^ (suppLC v).card ≤ s := by sorry

end BrickworkShadows
