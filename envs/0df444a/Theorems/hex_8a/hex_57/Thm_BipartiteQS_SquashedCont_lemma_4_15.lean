-- Prove2me | Theorems.hex_8a.hex_57.Thm_BipartiteQS_SquashedCont_lemma_4_15
-- name    : BipartiteQS.SquashedCont.lemma_4_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:03:31.906402+00:00
-- url     : https://prove2.me/theorems/8a57f50c-cee0-5a83-82a7-ed3fbe7e1bde
-- title:
--   Lemma 4.15 (Conditional Fannes' inequality) — $|S(A|B)_\rho-S(A|B)_\sigma|\le4\epsilon\log d+2h(\epsilon)$ for $\|\rho-\sigma\|_1\le\epsilon$, $d=\dim A$
-- statement:
--   Let $\rho_{AB}$ and $\sigma_{AB}$ be states on $\mathcal H_A\otimes\mathcal H_B$ with $\|\rho_{AB}-\sigma_{AB}\|_1\le\epsilon$ (full trace norm), $\epsilon\le1$, and let $d=\dim\mathcal H_A$ be the dimension of system $A$ only. Then
--   $$|S(A|B)_\rho-S(A|B)_\sigma|\le4\epsilon\log d+2h(\epsilon),$$
--   where $S(A|B)=S(AB)-S(B)$ is the conditional von Neumann entropy, $h$ the binary entropy and all logarithms are to base 2. (The proved platform theorem `QAlgorithms.Papers.Independent.Claimed50.P12.backgroundAlickiFannes` gives this bound at the exact distance $\epsilon=\|\rho-\sigma\|_1<1$.)
--
--   Differences from the source:
--   - reading: ‖ρ_AB − σ_AB‖₁ ≤ ε (no range for ε); bound contains h(ε) → hypothesis ε ≤ 1; reason: the binary entropy h is defined on [0, 1]; beyond 1 the printed bound has no value, and Lean's total binEntropy2 is negative there (|A| = 1, ε = 3/2: both conditional entropies vanish but 2h(3/2) < 0); excluded cases: ε > 1, where the printed expression is undefined
--   - encoding: S(A|B) = S(AB) − S(B); h binary entropy; log base 2; d the dimension of system A → vnEntropy ρ − vnEntropy (traceLeft ρ); published binEntropy2; Real.logb 2; Fintype.card A; reason: Lean convention; same values
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 4.15, p. 139

import Mathlib
import Definitions.hex_d2.hex_cd.Def_BipartiteQS_SquashedCont_Basic

namespace BipartiteQS.SquashedCont

open QAlgorithms

/-- Lemma 4.15 (Conditional Fannes' inequality [AF04]), p. 139: if `ρ_AB, σ_AB` are states with
`‖ρ_AB − σ_AB‖₁ ≤ ε` (full trace norm) and `d = dim A` is the dimension of system `A` only, then
`|S(A|B)_ρ − S(A|B)_σ| ≤ 4ε log d + 2h(ε)`, with `S(A|B) = S(AB) − S(B)`, `h` the binary entropy
and logs to base 2. `ε ≤ 1` is the domain of `h(ε)`. -/
theorem lemma_4_15 {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ σ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (ε : ℝ) (hε : ε ≤ 1) (hδ : traceNorm (ρ - σ) ≤ ε) :
    |(vnEntropy ρ - vnEntropy (traceLeft ρ)) - (vnEntropy σ - vnEntropy (traceLeft σ))| ≤
      4 * ε * Real.logb 2 (Fintype.card A : ℝ) + 2 * binEntropy2 ε := by sorry

end BipartiteQS.SquashedCont
