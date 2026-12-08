-- Prove2me | Theorems.hex_91.hex_76.Thm_BrickworkShadows_eq_81
-- name    : BrickworkShadows.eq_81
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:46:50.551322+00:00
-- url     : https://prove2.me/theorems/9176880d-34dc-5f8c-bfdf-3369bfd36d57
-- title:
--   Eq. (81) — $|\mathrm{supp}_{LC}(v)|>0.68n+0.12$ gives $\sigma^2_{BW}<\sigma^2_{LC}$ for $\mathrm{part}_{BW}(v)=(n/2),(n/2-1)$
-- statement:
--   (a) Periodic boundary, $\mathrm{part}_{BW}(v)=(n/2)$; (b) periodic or open boundary (every $v$, including open-boundary $v$ supported on qubit $1$ or $n$), $n\ge4$, $\mathrm{part}_{BW}(v)=(n/2-1)$. In both cases, if $|\mathrm{supp}_{LC}(v)|>0.68n+0.12$ (Eq. (81)) or $|\mathrm{supp}_{LC}(v)|\ge0.68(n+1)$ (the Sec. 4 form, p. 11), then $\sigma^2_{BW}=1/(v|S|v)<3^{|\mathrm{supp}_{LC}(v)|}=\sigma^2_{LC}$. (c) The open-boundary constant $\log_3\Gamma$ is negative.
--
--   Differences from the source:
--   - reading: "for open and periodic boundary conditions translates to the sufficient condition |supp_LC(v)| > 0.68n + 0.12"; Sec. 4: "if |supp_LC(v)| ≥ 0.68(n+1)"; "the constant term for open boundary conditions is actually negative" → (a) periodic with part_BW(v) = {M}, (b) any boundary with part_BW(v) = {M − 1}, M ≥ 2, under either condition; (c) Real.logb 3 Γ < 0; reason: the two cases named before (80); the Sec. 4 condition is the rounded form of the same threshold; the open constant of (80) is log₃ Γ = −0.631
--   - encoding: σ²_BW = 1/(v|S|v) and σ²_LC = 1/(v|S_LC|v) = 3^{|supp_LC(v)|} (Sec. 4 convention: variances up to first-moment terms) → comparisons of reciprocals written multiplicatively for the real frame element s = (v|S|v) with 0 < s proved, e.g. 1/s < X as 1 < X·s; reason: avoids the x/0 = 0 default; equivalent for s > 0, which is a conclusion
--   - reading: frame operator with effects E_{i,U} = U†|i⟩⟨i|U (Eq. (5)) → effects E_{i,U} = U|i⟩⟨i|U† with U = L_shift·L_align (the paper's D U₂ D† U₁), as in Eq. (17); reason: the paper evaluates (u|S|v) with Eq. (17), which uses U|i⟩⟨i|U†; with the literal Eq. (5) the periodic formula fails (n = 4, W(v) = 1⊗1⊗X⊗X gives 0.104, not Σ_pb(4) = 0.0528)
--   - encoding: n even, qubits 1,…,n (1-based), brick i of the second layer on (2i, 2i+1), n+1 ≡ 1 → n = 2M with [NeZero M], qubits Fin (2M) (0-based), brick j on (2j+1, (2j+2) mod 2M); part_BW(v) a Multiset ℕ; reason: Lean conventions; the same circuits and labels (the paper calls the order of part_BW(v) non-unique)
--   - encoding: independent Haar random two-qubit unitaries, E_U the expectation over the circuit → independent bricks with the published Haar probability measure haarU on U(4) (product measure brickMeasure), E_U a Bochner integral; frame elements are complex numbers, equated to real values; reason: Lean convention; the integrands are polynomial in the gate entries, hence integrable, and the values are real
-- source:
--   arXiv:2211.09835v2, App. D, Eqs. (80)-(81), p. 24; Sec. 4, p. 11

import Mathlib
import Definitions.hex_47.hex_de.Def_BrickworkShadows_ClosedForms
import Definitions.hex_99.hex_18.Def_BrickworkShadows_FrameOperator
import Definitions.hex_b4.hex_19.Def_BrickworkShadows_SupportedBricks

namespace BrickworkShadows

/-- arXiv:2211.09835v2, App. D, Eqs. (80)-(81), p. 24, with the Sec. 4 form, p. 11. For
`part_BW(v) = (n/2)` (periodic) or `part_BW(v) = (n/2 − 1)` (periodic or open, every `v`, including
open-boundary `v` supported on qubit 1 or `n`), the sufficient condition `|supp_LC(v)| > 0.68n + 0.12` (Eq. (81)), or the Sec. 4
condition `|supp_LC(v)| ≥ 0.68(n + 1)`, gives `σ²_BW = 1/(v|S|v) < 3^{|supp_LC(v)|} = σ²_LC`
(written multiplicatively as `(1/3)^{|supp_LC(v)|} < (v|S|v)`); and the open-boundary constant
`log₃ Γ` is negative. -/
theorem eq_81 :
    (∀ (M : ℕ) [NeZero M] (v : PauliLabel (2 * M)), partBW .periodic M v = {M} →
      (((suppLC v).card : ℝ) > 0.68 * (2 * M) + 0.12 ∨ ((suppLC v).card : ℝ) ≥ 0.68 * (2 * M + 1)) →
      ∃ s : ℝ, bwFrameElem haarU4 .periodic M v v = s ∧ 0 < s ∧
        (1 / 3 : ℝ) ^ (suppLC v).card < s) ∧
    (∀ (M : ℕ) [NeZero M] (β : Boundary) (v : PauliLabel (2 * M)), 2 ≤ M →
      partBW β M v = {M - 1} →
      (((suppLC v).card : ℝ) > 0.68 * (2 * M) + 0.12 ∨ ((suppLC v).card : ℝ) ≥ 0.68 * (2 * M + 1)) →
      ∃ s : ℝ, bwFrameElem haarU4 β M v v = s ∧ 0 < s ∧
        (1 / 3 : ℝ) ^ (suppLC v).card < s) ∧
    Real.logb 3 constGamma < 0 := by sorry

end BrickworkShadows
