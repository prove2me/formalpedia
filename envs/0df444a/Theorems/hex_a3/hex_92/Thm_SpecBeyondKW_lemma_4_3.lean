-- Prove2me | Theorems.hex_a3.hex_92.Thm_SpecBeyondKW_lemma_4_3
-- name    : SpecBeyondKW.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:02.410644+00:00
-- url     : https://prove2.me/theorems/a3927fe0-b735-5e65-8d54-ae7686530bbd
-- title:
--   Lemma 4.3 — closed form of the MGF of Z
-- statement:
--   In the setting of Proposition 4.1 ($|u\rangle\in\mathbb C^D$ a pure state, $n$ copies, $Z$ from Lemma 4.2): if $|t|<n$ and $O$ is PSD with $\|O\|_\infty\le1$, then
--   $$\mathbb E[e^{tZ}]=\det\!\Big(I-\tfrac tnO\Big)^{-1}\Big(\langle u|\big(I-\tfrac tnO\big)^{-1}|u\rangle\Big)^n.$$
--
--   Differences from the source:
--   - encoding: Z (Lemma 4.2’s construction from Y = ((n+D)/n) tr(O|v⟩⟨v|)) → zLaw D n O u: the law of G·Y with G ∼ gammaMeasure (n+D) (n+D) (shape n+D, rate n+D) independent of Y; reason: Mathlib parametrizes Gamma by rate = 1/scale; this is the Z of the proof of Proposition 4.1
--   - encoding: the identity of real numbers → real parts of det(I − (t/n)O) and ⟨u|(I − (t/n)O)⁻¹|u⟩, plus integrability of e^{tZ}; reason: both quantities are real (Hermitian matrices); integrability makes the expectation meaningful
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 4.3, p. 25 (PDF 25)

import Mathlib
import Definitions.hex_19.hex_69.Def_SpecBeyondKW_ZVariable

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Lemma 4.3** (the MGF of `Z`), arXiv:2607.27117v1, p. 25. Setting of Proposition 4.1: `n, D ≥ 1`, `|u⟩ ∈ ℂ^D` a
pure state, `Y = ((n + D)/n) tr(O|v⟩⟨v|)` with `|v⟩` Hayashi's outcome on `n` copies of `|u⟩`, and
`Z = G·Y` the random variable of Lemma 4.2 (`G ∼ Gamma(n + D, scale 1/(n + D))` independent of
`Y`; law `zLaw D n O u`). If `|t| < n` and `O` is positive semidefinite with `‖O‖_∞ ≤ 1`, then
`e^{tZ}` is integrable and
`E[e^{tZ}] = det(I − (t/n) O)⁻¹ · (⟨u| (I − (t/n) O)⁻¹ |u⟩)ⁿ`
(both factors are real: the matrices are Hermitian; the real parts are taken). -/
theorem lemma_4_3 (D n : ℕ) (hD : 0 < D) (hn : 0 < n) (u : Fin D → ℂ) (hu : IsUnitVec u)
    (O : Matrix (Fin D) (Fin D) ℂ) (hO : O.PosSemidef) (hOn : opNorm O ≤ 1) (t : ℝ)
    (ht : |t| < n) :
    Integrable (fun z : ℝ => Real.exp (t * z)) (zLaw D n O u) ∧
      ∫ z, Real.exp (t * z) ∂(zLaw D n O u) =
        ((1 - ((t / n : ℝ) : ℂ) • O).det.re)⁻¹ *
          ((star u ⬝ᵥ ((1 - ((t / n : ℝ) : ℂ) • O)⁻¹ *ᵥ u)).re) ^ n := by sorry

end SpecBeyondKW
