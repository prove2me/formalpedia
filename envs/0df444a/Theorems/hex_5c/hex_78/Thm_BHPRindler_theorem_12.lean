-- Prove2me | Theorems.hex_5c.hex_78.Thm_BHPRindler_theorem_12
-- name    : BHPRindler.theorem_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:57:32.255491+00:00
-- url     : https://prove2.me/theorems/5c7896f8-f9c8-5be3-aa88-311e3c5f2f2d
-- title:
--   Theorem 12 — every output block is $\sigma_A^{(k)}=\frac1d(kI+\sum_\alpha n_\alpha\lambda_\alpha^{(k)})$ with $k$-independent $n_\alpha$
-- statement:
--   Let $d\ge2$ and let $\lambda_\alpha$, $\alpha=1,\dots,L$ with $L=2d(d-1)$, be the generators $H_{ij}=e_{ii}-e_{jj}$ and $E_{ij}=e_{ij}$ ($i\ne j$) of $\mathfrak{sl}(d,\mathbb C)$ from Appendix A, and $\lambda_\alpha^{(k)}$ their $k$-th completely symmetric representation (the bosonic bilinear $\sum_{ij}a_i^\dagger(\lambda_\alpha)_{ij}a_j$ on $k$ photons). For every unit vector $\beta\in\mathbb C^d$ (input $\sum_i\beta_ia_i^\dagger|\mathrm{vac}\rangle$) there are complex numbers $n_\alpha$, independent of $k$, such that every block of the output (51)–(52) is
--   $$\sigma_A^{(k)}=\tfrac1d\Big(kI+\sum_{\alpha=1}^Ln_\alpha\lambda_\alpha^{(k)}\Big)\quad(k\ge1);$$
--   in particular $\sigma_A^{(1)}=\frac1d(I+\sum_\alpha n_\alpha\lambda_\alpha^{(1)})$, $\lambda_\alpha^{(1)}$ the fundamental representation.
--
--   Differences from the source:
--   - encoding: blocks indexed by k ≥ 1 (σ_A^{(k)}, σ_C^{(k)}) → Lean index k′ = k − 1 ≥ 0: sigmaA d β k′ = σ_A^{(k′+1)} on Sym^{k′+1}, sigmaC d β k′ = σ_C^{(k′+1)} on Sym^{k′}; reason: avoids natural-number subtraction k − 1; same family of statements
--   - encoding: input qudit Σ βᵢ a_i†|vac⟩ (normalized, standing assumption of Sec. 3.2) → unit vector β : Fin d → ℂ (DepolGaussian.IsUnitVec); reason: same inputs
--   - encoding: generators of sl(d,ℂ) in the Chevalley–Serre basis, L = 2d(d−1) → the family H_ij, E_ij over ordered pairs i ≠ j (GenIdx d, 2d(d−1) elements); reason: the paper’s overcomplete family (Remark p. 19, proof p. 26, Appendix A)
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Theorem 12, p. 19

import Mathlib
import Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Theorem 12** (arXiv:1007.0997v3, p. 19). Let `λ_α` (`α = 1, …, L`, `L = 2d(d−1)`) be the
generators `H_{ij} = e_{ii} − e_{jj}` and `E_{ij} = e_{ij}` (`i ≠ j`) of `sl(d, ℂ)` (Appendix A) and
`λ_α^{(k)}` their `k`-th completely symmetric representation. For `d ≥ 2` and every normalized input
`∑ᵢ βᵢ a_i†|vac⟩` there are numbers `n_α`, independent of `k`, such that every block of the output
is `σ_A^{(k)} = (1/d)(k I + ∑_α n_α λ_α^{(k)})` (53); in particular (`k = 1`)
`σ_A^{(1)} = (1/d)(I + ∑_α n_α λ_α^{(1)})` (54). Lean index `k = k' + 1`. -/
theorem theorem_12 (d : ℕ) (hd : 2 ≤ d) (β : Fin d → ℂ) (hβ : DepolGaussian.IsUnitVec β) :
    ∃ n : GenIdx d → ℂ, ∀ k : ℕ,
      sigmaA d β k =
        (1 / (d : ℂ)) • (((k : ℂ) + 1) • (1 : Matrix (Sym d (k + 1)) (Sym d (k + 1)) ℂ) +
          ∑ α, n α • dGamma d (k + 1) (gen α)) := by sorry

end BHPRindler
