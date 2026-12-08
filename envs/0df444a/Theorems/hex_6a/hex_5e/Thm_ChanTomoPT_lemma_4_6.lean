-- Prove2me | Theorems.hex_6a.hex_5e.Thm_ChanTomoPT_lemma_4_6
-- name    : ChanTomoPT.lemma_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:50:22.651592+00:00
-- url     : https://prove2.me/theorems/6a5eac73-8f26-5770-901e-ba63e4e59ef8
-- title:
--   Lemma 4.6 — |V⟩⟩⟨⟨V|^{⊗n} ≤ Σ_i λ_i Γ_i with Σ λ_i ≤ 4(D−d)²d_min² exp(√(8nε²(D−d)d_min))
-- statement:
--   Let $d_{\min}=\min\{d,D-d\}$ and suppose $n\le\frac1{2e^4}(D-d)d_{\min}/\varepsilon^2$. There are positive $\lambda_0,\dots,\lambda_n$ such that for any $V\in N$: $\sum_i\lambda_i\le4(D-d)^2d_{\min}^2\exp(\sqrt{8n\varepsilon^2(D-d)d_{\min}})$ and $|V\rangle\!\rangle\langle\!\langle V|^{\otimes n}\le\sum_i\lambda_i\Gamma_i$.
--
--   Differences from the source:
--   - reading: Section 4.2.1 standing assumptions → D > d, ε ∈ (0, 1/2), positive integer d′ ≤ min{d, D − d} as hypotheses; reason: trap 19: section assumptions are binders
--   - generalization: for any V ∈ N (N ⊆ {V_{ε,U}} of Theorem 4.4) → for every V_{ε,U}, U ∈ U_{D−d}; reason: every N of Theorem 4.4 is a subset; the λ_i are still chosen before V
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 4.6, p. 35

import Mathlib
import Definitions.hex_e7.hex_43.Def_ChanTomoPT_TypeII

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 4.6** (arXiv:2604.17369v2, Lemma 4.6, p. 35). In the Type II construction (§4.2.1),
with `d_min = min{d, D − d}`, suppose `n ≤ (D − d) d_min / (2e⁴ ε²)`. There are positive numbers
`λ_0, …, λ_n` such that for every `V ∈ N`
`∑_i λ_i ≤ 4 (D − d)² d_min² exp(√(8 n ε² (D − d) d_min))` and `|V⟩⟩⟨⟨V|^{⊗n} ≤ ∑_i λ_i Γ_i` (46).

`N` is any subset of `{V_{ε,U} | U ∈ U_{D−d}}` in Theorem 4.4; the `λ_i` are chosen first and the
operator inequality is stated for every `V_{ε,U}`, `U ∈ U_{D−d}`. `≤` is the Löwner order. -/
theorem lemma_4_6 (d D d' n : ℕ) (hdD : d < D) (hd'0 : 0 < d') (hd'1 : d' ≤ d) (hd'2 : d' ≤ D - d)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hn : (n : ℝ) ≤ 1 / (2 * Real.exp 4) * ((D : ℝ) - d) * (min d (D - d) : ℕ) / ε ^ 2) :
    ∃ lam : Fin (n + 1) → ℝ, (∀ i, 0 < lam i) ∧
      ∑ i, lam i ≤ 4 * ((D : ℝ) - d) ^ 2 * ((min d (D - d) : ℕ) : ℝ) ^ 2 *
        Real.exp (Real.sqrt (8 * n * ε ^ 2 * ((D : ℝ) - d) * (min d (D - d) : ℕ))) ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin (D - d)) ℂ,
        (∑ i : Fin (n + 1), ((lam i : ℝ) : ℂ) • GammaII d D d' n ε i -
          outerVec (vecPow (VII d D d' ε U) n)).PosSemidef := by sorry

end ChanTomoPT
