-- Prove2me | Theorems.hex_bd.hex_2f.Thm_BipartiteQS_SquashedCont_corollary_4_16
-- name    : BipartiteQS.SquashedCont.corollary_4_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:52.125088+00:00
-- url     : https://prove2.me/theorems/bd2fab85-4294-505d-8358-432ed74b4a54
-- title:
--   Corollary 4.16 — $|E_{sq}(\rho)-E_{sq}(\sigma)|\le16\sqrt{2\epsilon}\log d+4h(2\sqrt{2\epsilon})$ whenever $\delta(\rho,\sigma)\le\epsilon$
-- statement:
--   Squashed entanglement $E_{sq}(\rho_{AB})=\inf\tfrac12 I(A;B|E)$ (infimum over all extensions $\rho_{ABE}$ of $\rho_{AB}$, with $E$ of finite, unbounded dimension; $I(A;B|E)=S(AE)+S(BE)-S(ABE)-S(E)$, logarithms to base 2) is asymptotically continuous: for all states $\rho,\sigma$ on $\mathcal H_A\otimes\mathcal H_B$ and every $\epsilon\le\tfrac18$ with $\delta(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1\le\epsilon$,
--   $$|E_{sq}(\rho)-E_{sq}(\sigma)|\le 16\sqrt{2\epsilon}\,\log d+4h\bigl(2\sqrt{2\epsilon}\bigr),$$
--   where $d=\dim\mathcal H_A$ and $h$ is the binary entropy (base 2). The range $\epsilon\le\tfrac18$ is where $h(2\sqrt{2\epsilon})$ is defined.
--
--   Differences from the source:
--   - reading: for all ρ, σ with δ(ρ, σ) ≤ ε (no range for ε); bound contains h(2√(2ε)) → hypothesis ε ≤ 1/8; reason: the binary entropy h is defined on [0, 1], and 2√(2ε) ≤ 1 iff ε ≤ 1/8 (the proof applies Lemma 4.15 at ‖·‖₁ ≤ 2√(2ε), which needs this); beyond 1/8 the printed bound is undefined, and Lean's total binEntropy2 is negative there, which would make the formula false (|A| = 1, ε = 0.13: both E_sq vanish but 4h(1.0198) < 0); excluded cases: ε > 1/8, where the printed expression has no value
--   - reading: d (not defined in the corollary) → d = |A| = dim H_A; reason: the proof applies Lemma 4.15 to S(A|E) and S(A|BE), whose d is "the dimension of system A only"
--   - reading: "E_sq satisfies As Cont, more precisely:" followed by the explicit bound → the explicit bound only; reason: the explicit bound is the corollary's content and its proof shows nothing else ("|I(A;B|E)_ρ − I(A;B|E)_σ| ≤ ε′ log d for some ε′(ε) → 0", with ε′ ~ √ε); Table 3.2's As Cont with a linear c ε log d is not what the proof yields, so the qualitative clause is read as this modulus
--   - encoding: E_sq (Definition 4.1); δ(ρ, σ) = ½‖ρ − σ‖₁; h binary entropy; log base 2 → published Dependency50.P19.squashed; traceDist = traceNorm(ρ − σ)/2; published binEntropy2; Real.logb 2; reason: same objects; for states the sInf in squashed is the true infimum
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 4.16, p. 139

import Mathlib
import Definitions.hex_d2.hex_cd.Def_BipartiteQS_SquashedCont_Basic

namespace BipartiteQS.SquashedCont

open QAlgorithms

/-- Corollary 4.16, p. 139: for all states `ρ, σ` on `H_A ⊗ H_B` with `δ(ρ, σ) ≤ ε`
(and `ε ≤ 1/8`, where `h(2√(2ε))` is defined),
`|E_sq(ρ) − E_sq(σ)| ≤ 16 √(2ε) log d + 4 h(2√(2ε))`, `d = dim H_A`, logs to base 2. -/
theorem corollary_4_16 {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ σ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (ε : ℝ) (hε : ε ≤ 1 / 8) (hδ : traceDist ρ σ ≤ ε) :
    |QAlgorithms.Papers.Independent.Dependency50.P19.squashed ρ -
        QAlgorithms.Papers.Independent.Dependency50.P19.squashed σ| ≤
      16 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card A : ℝ) +
        4 * binEntropy2 (2 * Real.sqrt (2 * ε)) := by sorry

end BipartiteQS.SquashedCont
