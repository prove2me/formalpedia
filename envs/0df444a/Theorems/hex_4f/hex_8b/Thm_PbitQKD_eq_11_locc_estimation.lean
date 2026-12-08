-- Prove2me | Theorems.hex_4f.hex_8b.Thm_PbitQKD_eq_11_locc_estimation
-- name    : PbitQKD.eq_11_locc_estimation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:55.731279+00:00
-- url     : https://prove2.me/theorems/4f8b56f7-edc1-5cbd-9499-736cd8ca7e6c
-- title:
--   Eq. (11) (corrected: $n-2m_z$ in the de Finetti term; $2r\le m'$) — LOCC product-observable estimate of the twisted phase error
-- statement:
--   One site is $AA'\otimes BB'$ with Alice's $AA'$ and Bob's $BB'$ both $\mathbb C^\ell$; $D=\ell^2$ is the site dimension (the paper's $d^2d'$) and $t=\ell^2$ the number of local basis elements per side (the paper's $t=d^2d'$). Let $\Gamma$ be a Hermitian unitary on one site (the paper's $\Gamma_x=U(\sigma_x\otimes\sigma_x\otimes I)U^\dagger$; $\|\Gamma\|_{HS}^2=D$), $\{O_j\}_{j<t}$ and $\{O'_j\}_{j<t}$ Hermitian trace-orthonormal bases of the operators on $AA'$ and on $BB'$, and $s_{j_aj_b}=\operatorname{Tr}(\Gamma(O_{j_a}\otimes O'_{j_b}))$, so $\Gamma=\sum s_{j_aj_b}O_{j_a}\otimes O'_{j_b}$ (Eq. (10)). Let $m'\ge1$, $m_z=t^2m'$, $2r\le m'$, $n\ge2m_z+1$, $\delta>0$, and let the state on $n$ sites be permutation invariant.
--
--   The first $m_z$ sites form $t^2$ groups of $m'$ sites, one per pair $(j_a,j_b)$; on each site of group $(j_a,j_b)$ the product observable $O_{j_a}\otimes O'_{j_b}$ is measured (its outcome is the product of Alice's and Bob's local outcomes), and $\bar\mu_{\mathrm{locc}}=\sum s_{j_aj_b}\cdot(\text{mean outcome of group }(j_a,j_b))$. On each of the last $n-m_z$ sites $\Gamma$ is measured and $\bar\mu_{\mathrm{ideal}}$ is the mean outcome. Under the Born law of this measurement,
--   $$\Pr(|\bar\mu_{\mathrm{ideal}}-\bar\mu_{\mathrm{locc}}|>\delta)\le 2e^{-\frac{(n-2m_z)(r+1)}{2n}+\frac12D^2\ln(n-2m_z)}+(t^2+1)\,2^{-\left[\frac{\delta^2}{36t^2D}-H(r/m')\right]m'+D\log_2(m'/2+1)}+2e^{-\frac{m_z\delta^2}{144D}},$$
--   with $H$ the binary entropy in bits.
--
--   Differences from the source:
--   - correction: first term 2e^{−(n−m_z)(r+1)/(2n) + ½d⁴d′² ln(n−m_z)} → 2e^{−(n−2m_z)(r+1)/(2n) + ½D² ln(n−2m_z)}; reason: evidence: the stated substitution n + 2m → n, m → m_z turns Theorem 3's n into n − 2m_z; the printed (n − m_z) is a stronger bound that Theorem 3 does not give (for r ≳ D² ln n the term decreases in its first argument)
--   - correction: r free (H(rt²/m_z) only needs r ≤ m′) → 2r ≤ m′; reason: evidence: the bound adapts Theorem 3, whose proof uses Theorem 1 item 3 with n′ = m′ (r ≤ n′/2); excluded cases m′/2 < r ≤ m′
--   - reading: µ̄_ideal, the outcome of Γ^ideal_{x av} on the m_z test sites → directMean: the mean Γ-outcome on the last n − m_z sites; reason: the adaptation of Theorem 3 identifies µ̄_ideal with ⟨Σ⟩^{(m+n)}_emp, the direct mean on the other n − m_z sites
--   - reading: 'by means of random sampling, we can assume permutation symmetry' → the state on n sites is permutation invariant (InvariantCopyState); reason: the hypothesis of Theorem 3 that (11) adapts
--   - generalization: Γx = U(σx⊗σx⊗I)U† with local dimensions d√d′ on AA′ and BB′ → any Hermitian unitary Γ on a site AA′⊗BB′ with AA′ ≅ BB′ ≅ ℂ^ℓ of any common dimension ℓ; reason: Γx is Hermitian and unitary and ‖Γ‖²_HS = D, all the bound uses; ℓ = d√d′ is the paper's case
--   - encoding: LOCC: Alice and Bob measure O_{ja} and O_{jb} locally and multiply their results → spectral measurement of O_{ja} ⊗ O′_{jb} on each site of its group (HSDecomposition with these intermediate operators); reason: the product of the local outcomes has the same joint law over all sites as the spectral measurement of the product observable (its eigenprojector for μ is Σ_{λλ′=μ} Π_λ ⊗ Π′_{λ′})
--   - encoding: t² | m_z, m_z/t² sites per group, constants d⁴d′², 36t²d²d′, d′d², 144d′d² → m_z = t²·m′ with m′ ≥ 1, n > 2m_z, δ > 0; constants D², 36t²D, D, 144D with D = |J×J|; reason: D = d²d′, so the constants are the printed ones; n > 2m_z keeps ln(n − 2m_z) defined
-- source:
--   Horodecki, Horodecki, Horodecki, Leung, Oppenheim, arXiv:quant-ph/0608195v4, Eq. (11) (Sec. II-D, p. 9), p. 9

import Mathlib
import Definitions.hex_32.hex_4a.Def_QAlgorithms_Papers_Independent_Advance50_P30

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P30
open QAlgorithms.Papers.Independent.Gap48.P20 (Copies)
open QAlgorithms.Papers.Independent.Information100.P21 (Op Vec)
open scoped Matrix Kronecker ComplexConjugate ComplexOrder

noncomputable section

namespace PbitQKD

attribute [local instance] Classical.decEq Classical.propDecidable

/-- **Eq. (11)** (Horodecki, Horodecki, Horodecki, Leung, Oppenheim, arXiv:quant-ph/0608195v4,
Sec. II-D, p. 9), with the first term repaired (`n − 2m_z` for the printed `n − m_z`).

One site is `AA' ⊗ BB'` with Alice's `AA'` and Bob's `BB'` both `ℂ^J`, `ℓ = |J|`; so
`D := dim = ℓ²` (the paper's `d²d'`) and each side has `t := ℓ²` local basis elements (the paper's
`t = d²d'`). `Γ` is a Hermitian unitary on one site (the paper's `Γ_x = U(σ_x ⊗ σ_x ⊗ I)U†`, so
`‖Γ‖²_HS = D`), `S` is its spectral measurement. `Oa, Ob` are Hermitian trace-orthonormal bases of
the operators on `AA'` and on `BB'`; the decomposition `Dc` has the `t²` product observables
`Oa ja ⊗ Ob jb` (block `(ja, jb)`) with coefficients `s_{ja jb} = Tr(Γ (Oa ja ⊗ Ob jb))` (Eq. (10)).
With `m_z = t²·m'` (`m'` sites per block, the first `m_z` sites) and `n` sites in total, each product
observable is measured on each site of its block (the law of the product of Alice's and Bob's local
outcomes) and `Γ` on each of the last `n − m_z` sites; `µ̄_locc = indirectMean`,
`µ̄_ideal = directMean`. For a permutation-invariant state, `2r ≤ m'`, `n ≥ 2m_z + 1`, `δ > 0`:
`Pr(|µ̄_ideal − µ̄_locc| > δ) ≤ 2 e^{−(n−2m_z)(r+1)/(2n) + ½D² ln(n−2m_z)}
  + (t² + 1) 2^{−[δ²/(36 t² D) − H(r/m')] m' + D log₂(m'/2 + 1)} + 2 e^{−m_z δ²/(144 D)}`. -/
theorem eq_11_locc_estimation {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (t : ℕ) (ht : t = Fintype.card J ^ 2)
    (Oa Ob : Fin t → Op J)
    (hOa : ∀ j, (Oa j).IsHermitian) (hOb : ∀ j, (Ob j).IsHermitian)
    (hOa_on : ∀ i j, (Oa i * Oa j).trace = if i = j then 1 else 0)
    (hOb_on : ∀ i j, (Ob i * Ob j).trace = if i = j then 1 else 0)
    (Gam : Op (J × J)) (hGam_herm : Gam.IsHermitian) (hGam_sq : Gam * Gam = 1)
    (Dc : HSDecomposition (J × J) (t * t))
    (hDc_op : ∀ ja jb : Fin t,
      (Dc.intermediate (finProdFinEquiv (ja, jb))).operator = Oa ja ⊗ₖ Ob jb)
    (hDc_coeff : ∀ ja jb : Fin t,
      Dc.coeff (finProdFinEquiv (ja, jb)) = (Gam * (Oa ja ⊗ₖ Ob jb)).trace.re)
    (S : Spectral (J × J)) (hS : S.operator = Gam)
    (mp n r : ℕ) (hmp : 0 < mp) (hr : 2 * r ≤ mp) (hn : 2 * (t * t * mp) < n)
    (rho : Op (Copies (J × J) (t * t * mp + (n - t * t * mp))))
    (hrho : IsDensityMatrix rho) (hinv : InvariantCopyState rho)
    (delta : ℝ) (hdelta : 0 < delta) :
    estimationEvent Dc S mp (n - t * t * mp) rho
        (fun out => |directMean S out - indirectMean Dc out| > delta) ≤
      2 * Real.exp (-(((n : ℝ) - 2 * (t * t * mp : ℕ)) * ((r : ℝ) + 1)) / (2 * (n : ℝ)) +
          ((Fintype.card (J × J) : ℝ) ^ 2 / 2) * Real.log ((n : ℝ) - 2 * (t * t * mp : ℕ))) +
        ((t : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (-((delta ^ 2 / (36 * (t : ℝ) ^ 2 * Fintype.card (J × J)) -
            binEntropy2 ((r : ℝ) / mp)) * (mp : ℝ)) +
          (Fintype.card (J × J) : ℝ) * Real.logb 2 ((mp : ℝ) / 2 + 1)) +
        2 * Real.exp (-((t * t * mp : ℕ) : ℝ) * delta ^ 2 / (144 * (Fintype.card (J × J) : ℝ))) := by sorry

end PbitQKD
