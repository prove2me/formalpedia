-- Prove2me | Theorems.hex_4d.hex_97.Thm_MultiunitProphetEVT_proposition_7_2
-- name    : MultiunitProphetEVT.proposition_7_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:50.797483+00:00
-- url     : https://prove2.me/theorems/4d975e8f-26d9-5c6a-a7af-f9511bbd256e
-- title:
--   Proposition 7.2 (Competition complexity for γ ∈ (0, 1)) — $\mathcal C^{DP}_k(F)=ACR_k(F)^{-1/\gamma}$, $\mathcal C^{CE}_k(F)=apx_k(F)^{-1/\gamma}$
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ in $D_\gamma$ with $\gamma\in(0,1)$ and fix $k\ge1$. With $\mathcal C^\pi_k(F)=\liminf_{n}\inf_{m\ge n}\{m/n: ACR^\pi_k(F)\,U(m)\ge U(n)\}$ (eq. (22)),
--   $$\mathcal C^{DP}_k(F)=ACR_k(F)^{-1/\gamma},\qquad \mathcal C^{CE}_k(F)=apx_k(F)^{-1/\gamma},$$
--   the CE identity for continuous $F$.
--
--   Differences from the source:
--   - encoding: F a distribution over R+ → μ a probability measure on ℝ with μ(−∞, 0) = 0; reason: Lean convention; the same laws
--   - reading: C^π_k(F) (Definition 7.1 and its 'equivalently' (22)) → compCplx μ A, eq. (22); reason: the proof (PDF 17) works with (22); the equivalence of (22) with Definition 7.1's V^π(m,k) ≥ µ_{n,k} is asserted, not proved
--   - reading: CE identity without a continuity hypothesis → CE identity under Continuous (cdf μ); reason: apx_k(F) is defined under Section 4's standing assumption that F is continuous (p. 8)
--   - encoding: ACR_k(F), apx_k(F) as numbers → every limit A of V^π(n,k)/µ_{n,k}; reason: the definitions of ACR_k and apx_k (pp. 6, 8)
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Proposition 7.2 (Competition complexity for γ ∈ (0, 1)), p. 16 (PDF 16)

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Definitions.hex_7c.hex_17.Def_MultiunitProphetEVT_CompComplexity

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Proposition 7.2 (Competition complexity for γ ∈ (0, 1))** (Kong and Murthy, Multiunit
I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Proposition 7.2,
p. 16 (PDF 16)). Let `F ∈ D_γ` with `γ ∈ (0, 1)` and fix `k ≥ 1`. Then
`𝒞^DP_k(F) = ACR_k(F)^{−1/γ}` and `𝒞^CE_k(F) = apx_k(F)^{−1/γ}`, with `𝒞^π_k` given by eq. (22).

**Formalization Note.**
* `𝒞^π_k(F)` is `compCplx μ A` (eq. (22)) with `A = ACR_k(F)` (DP) or `A = apx_k(F)` (CE), each
  being any limit `A` of `V^π(n, k)/µ_{n,k}` (Theorems 3.1 and 4.1 give existence). The claim is
  about eq. (22), the form the proof uses, not about Definition 7.1's `V^π(m, k) ≥ µ_{n,k}`.
* `F` is the paper's model law over `ℝ₊` (finite mean implied by `γ < 1`). The CE half carries
  Section 4's standing assumption that `F` is continuous; the DP half does not need it. -/
theorem proposition_7_2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ))
    (k : ℕ) (hk : 1 ≤ k) :
    (∀ A : ℝ, Tendsto (fun n : ℕ => dpVal μ n k / prophetVal μ n k) atTop (nhds A) →
      compCplx μ A = A ^ (-1 / γ)) ∧
    (Continuous (fun x : ℝ => cdf μ x) →
      ∀ A : ℝ, Tendsto (fun n : ℕ => ceVal μ n k / prophetVal μ n k) atTop (nhds A) →
        compCplx μ A = A ^ (-1 / γ)) := by sorry

end MultiunitProphetEVT
