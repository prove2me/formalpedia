-- Prove2me | Theorems.hex_70.hex_64.Thm_BrickworkShadows_half_supported
-- name    : BrickworkShadows.half_supported
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:40.808159+00:00
-- url     : https://prove2.me/theorems/70648d49-ad87-548f-8c77-f5596de298be
-- title:
--   Sec. 4 — half-supported bricks: $\sigma^2_{LC}=3^{n/2}<1.75^n<0.8\cdot2^n<\sigma^2_{BW}$
-- statement:
--   For periodic boundary conditions and every brick of the second layer half supported (so $\mathrm{part}_{BW}(v)=(n/2)$): $|\mathrm{supp}_{LC}(v)|=n/2$, $\sigma^2_{LC}=1/(v|S_{LC}|v)=3^{n/2}$, and $3^{n/2}<1.75^n<0.8\cdot2^n<\sigma^2_{BW}=1/(v|S|v)$ for every even $n\ge2$; so local Clifford shadows have the smaller sample complexity.
--
--   Differences from the source:
--   - encoding: σ²_BW = 1/(v|S|v) and σ²_LC = 1/(v|S_LC|v) = 3^{|supp_LC(v)|} (Sec. 4 convention: variances up to first-moment terms) → comparisons of reciprocals written multiplicatively for the real frame element s = (v|S|v) with 0 < s proved, e.g. 1/s < X as 1 < X·s; reason: avoids the x/0 = 0 default; equivalent for s > 0, which is a conclusion
--   - reading: frame operator with effects E_{i,U} = U†|i⟩⟨i|U (Eq. (5)) → effects E_{i,U} = U|i⟩⟨i|U† with U = L_shift·L_align (the paper's D U₂ D† U₁), as in Eq. (17); reason: the paper evaluates (u|S|v) with Eq. (17), which uses U|i⟩⟨i|U†; with the literal Eq. (5) the periodic formula fails (n = 4, W(v) = 1⊗1⊗X⊗X gives 0.104, not Σ_pb(4) = 0.0528)
--   - encoding: n even, qubits 1,…,n (1-based), brick i of the second layer on (2i, 2i+1), n+1 ≡ 1 → n = 2M with [NeZero M], qubits Fin (2M) (0-based), brick j on (2j+1, (2j+2) mod 2M); part_BW(v) a Multiset ℕ; reason: Lean conventions; the same circuits and labels (the paper calls the order of part_BW(v) non-unique)
--   - encoding: independent Haar random two-qubit unitaries, E_U the expectation over the circuit → independent bricks with the published Haar probability measure haarU on U(4) (product measure brickMeasure), E_U a Bochner integral; frame elements are complex numbers, equated to real values; reason: Lean convention; the integrands are polynomial in the gate entries, hence integrable, and the values are real
-- source:
--   arXiv:2211.09835v2, Sec. 4, p. 11

import Mathlib
import Definitions.hex_99.hex_18.Def_BrickworkShadows_FrameOperator
import Definitions.hex_b4.hex_19.Def_BrickworkShadows_SupportedBricks
import Definitions.hex_4d.hex_3e.Def_BrickworkShadows_Clifford

namespace BrickworkShadows

/-- arXiv:2211.09835v2, Sec. 4, p. 11, second bullet. For periodic boundary conditions and every
brick half supported (so `part_BW(v) = (n/2)`): `|supp_LC(v)| = n/2`,
`σ²_LC = 1/(v|S_LC|v) = 3^{n/2}`, and `3^{n/2} < 1.75^n < 0.8 · 2^n < σ²_BW = 1/(v|S|v)` for every
even `n = 2M ≥ 2`, so local Clifford shadows have the smaller sample complexity (Sec. 4 convention:
variances up to first-moment terms). The last comparison is written multiplicatively with
`(v|S|v) > 0`. -/
theorem half_supported (M : ℕ) [NeZero M] (v : PauliLabel (2 * M))
    (hhalf : ∀ j, halfSupported M v j) :
    (suppLC v).card = M ∧
    lcFrameElem (2 * M) v v = (((1 / 3 : ℝ) ^ M : ℝ) : ℂ) ∧
    (3 : ℝ) ^ M < 1.75 ^ (2 * M) ∧ (1.75 : ℝ) ^ (2 * M) < 0.8 * 2 ^ (2 * M) ∧
    ∃ s : ℝ, bwFrameElem haarU4 .periodic M v v = s ∧ 0 < s ∧ 0.8 * 2 ^ (2 * M) * s < 1 := by sorry

end BrickworkShadows
