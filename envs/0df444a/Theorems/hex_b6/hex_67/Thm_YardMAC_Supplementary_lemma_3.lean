-- Prove2me | Theorems.hex_b6.hex_67.Thm_YardMAC_Supplementary_lemma_3
-- name    : YardMAC.Supplementary.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:38.094715+00:00
-- url     : https://prove2.me/theorems/b6670077-3b91-5602-bf2a-e41b3e7d02a2
-- title:
--   Lemma 3 — continuity of coherent information $|I_c(A\rangle B)_\rho-I_c(A\rangle B)_\sigma|\le2H(\epsilon)+4\epsilon\log|A|$
-- statement:
--   Let $\rho_{AB}$ and $\sigma_{AB}$ be two states (density matrices) of a finite-dimensional bipartite system $AB$, and let $0\le\epsilon\le1$ satisfy
--   $$|\rho-\sigma|_1\le\epsilon,$$
--   where $|M|_1=\operatorname{Tr}\sqrt{M^\dagger M}$ is the full (unhalved) trace norm. Then
--   $$\bigl|I_c(A\rangle B)_\rho-I_c(A\rangle B)_\sigma\bigr|\;\le\;2H(\epsilon)+4\log|A|\,\epsilon,$$
--   where $I_c(A\rangle B)_\omega=H(B)_\omega-H(AB)_\omega$ is the coherent information, $H(\epsilon)=-\epsilon\log\epsilon-(1-\epsilon)\log(1-\epsilon)$ is the binary entropy function, $|A|$ is the dimension of $A$, and all logarithms are to base 2.
--
--   This is the Alicki–Fannes continuity bound: states close in trace distance have close coherent informations, with a bound depending only on the dimension of $A$.
--
--   Differences from the source:
--   - reading: "|ρ − σ|₁ ≤ ε" with no stated range for ε, H(ε) "the binary entropy function" → 0 ≤ ε ≤ 1; reason: the binary entropy function is defined on [0, 1]; outside it the bound has no meaning (Lean's binary entropy extended by log|x| is negative for ε ∈ (1, 2], e.g. at |A| = 1, ε = 1.5 the right side is 2h₂(1.5) ≈ −2.75 < 0 = left side), and the endpoint ε = 1 is kept
--   - encoding: the binary entropy H(ε) and log|A| in bits → binEntropy2 ε = Real.binEntropy ε / log 2 and Real.logb 2 (card A); reason: same values on [0, 1]
-- source:
--   arXiv:quant-ph/0506050v1, Lemma 3 (Continuity of coherent information), p. 76

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_31.hex_d9.Def_YardMAC_Supplementary_Entropy

noncomputable section

namespace YardMAC.Supplementary

open QAlgorithms

/-- Lemma 3 (Continuity of coherent information), p. 76 (PDF 85), Alicki–Fannes [4].
`ρ, σ` are states of a finite-dimensional bipartite system `AB` with `|ρ − σ|₁ ≤ ε`
(full, unhalved trace norm); `H(ε) = binEntropy2 ε` is the binary entropy in bits, defined on
`[0, 1]`, so `0 ≤ ε ≤ 1`; `log |A| = log₂ (card A)`. -/
theorem lemma_3 {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ σ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hdist : traceNorm (ρ - σ) ≤ ε) :
    |coherentInfo ρ - coherentInfo σ| ≤
      2 * binEntropy2 ε + 4 * Real.logb 2 (Fintype.card A) * ε := by sorry

end YardMAC.Supplementary
