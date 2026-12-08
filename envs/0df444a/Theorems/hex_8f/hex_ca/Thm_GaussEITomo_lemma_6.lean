-- Prove2me | Theorems.hex_8f.hex_ca.Thm_GaussEITomo_lemma_6
-- name    : GaussEITomo.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:57:02.529273+00:00
-- url     : https://prove2.me/theorems/8fca5cae-0ba3-5ecc-8410-f2d0fb7e65a8
-- title:
--   Lemma 6 — first-moment derivative at a diagonal Gaussian state: $\|\partial_\alpha\rho(D,\alpha t')\|_1=\|\sum_kt_k[R_k,\rho(D,0)]\|_1\le2\|(D+\mathbb 1)^{-1/2}t'\|_2$
-- statement:
--   Let $D=\mathrm{diag}(d_1,d_1,\dots,d_n,d_n)$ with all $d_j\ge1$, $t'\in\mathbb R^{2n}$ and $t=\Omega t'$. The family of Gaussian states $\alpha\mapsto\rho(D,\alpha t')$, $\alpha\in\mathbb R$, is differentiable at $\alpha=0$ in trace norm, and
--
--   $$\Big\|\frac{\partial}{\partial\alpha}\rho(D,\alpha t')\Big|_{\alpha=0}\Big\|_1=\Big\|\sum_{k=1}^{2n}t_k[\hat R_k,\rho(D,0)]\Big\|_1\le2\big\|(D+\mathbb 1)^{-1/2}t'\big\|_2 .$$
--
--   Differences from the source:
--   - reading: $D=\mathbb 1_2\otimes d$, $d\ge1$ → $D=\bigoplus_j\mathrm{diag}(d_j,d_j)$ with every $d_j\ge1$; reason: in the interleaved ordering (S8) the diagonal Williamson form is (S19); the proof treats $\rho(D,0)$ as a product of thermal states (S37)
--   - encoding: $\rho(D,\alpha t')$ and the trace-norm derivative → any density operators $f(\alpha)$ with `GaussianAt` moments $(\alpha t',D)$; existence of the trace-norm derivative $\Delta$ is part of the conclusion; $[\hat R_k,\rho]$ is the commutator of Fock matrices; trace norms in $[0,\infty]$; reason: the unique Gaussian state with these moments; the unbounded $\hat R_k$ act on Fock matrices entrywise
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Lemma 6, p. 15, Eq. (S36)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_b8.hex_de.Def_GaussEITomo_Fock

open scoped ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature)

namespace GaussEITomo

/-- **Lemma 6 (perturbation bound: first moment).** arXiv:2508.14979v2, Lemma 6, p. 15, Eq. (S36).

Let `D = diag(d₁, d₁, …, dₙ, dₙ)` with every `d_j ≥ 1` and `t′ ∈ ℝ²ⁿ`, `t = Ω t′`. For the family
of Gaussian states `ρ(D, α t′)`, `α ∈ ℝ`, the trace-norm derivative at `α = 0` exists and
`‖∂_α ρ(D, αt′)|_{α=0}‖₁ = ‖∑_{k=1}^{2n} t_k [R̂_k, ρ(D, 0)]‖₁ ≤ 2 ‖(D + 𝟙)^{−1/2} t′‖₂`.

**Formalization Note.** `f α` is any density operator with `GaussianAt (f α) (α t′) D` (the unique
Gaussian state with these moments). The paper's `D = 𝟙₂ ⊗ d` is read, in the interleaved ordering,
as `⊕_j diag(d_j, d_j)` (S19). `[R̂_k, ρ]` is the commutator of Fock-basis arrays (`kcomm`). Trace
norms are the nuclear norm `traceSize` in `[0, ∞]`. -/
theorem lemma_6 (n : ℕ) (d : Fin n → ℝ) (hd : ∀ j, 1 ≤ d j)
    (t' : InterleavedQuadrature (Fin n) → ℝ)
    (f : ℝ → State (Occupation (Fin n)))
    (hf : ∀ α : ℝ, GaussianAt (f α).coefficients (α • t') (pairDiag d)) :
    ∃ Δ, HasTraceNormDeriv (fun α => (f α).coefficients) Δ ∧
      traceSize Δ = traceSize (∑ k, (((Omega (Fin n)).mulVec t' k : ℝ) : ℂ) •
        kcomm (quadOp k) (f 0).coefficients) ∧
      traceSize Δ ≤ ENNReal.ofReal (2 * vnorm2 ((invSqrt (pairDiag d + 1)).mulVec t')) := by sorry

end GaussEITomo
