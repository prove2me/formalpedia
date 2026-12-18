-- Prove2me | Theorems.hex_d9.hex_af.Thm_StreamDQI_claim_4_2
-- name    : StreamDQI.claim_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:11.357123+00:00
-- url     : https://prove2.me/theorems/d9afcc83-e907-5804-99b5-3daa1a0b6d02
-- title:
--   Claim 4.2 (proof of Theorem 1.5) (p. 18): second-moment bound: the mass on score < αn is O_α(1/n)
-- statement:
--   Setting of Section 4.1 ($0<\alpha<\alpha_\star$, $\lambda\in(0,1/4)$ with $\beta>\alpha$). For $u\in\mathbb F_q^K$ let $p_u=|\langle u|V|\Phi\rangle|^2$ with $V|e\rangle=(F_q^{-1})^{\otimes K}|G_He\rangle$. There is $C$ depending only on $\alpha,\lambda$ with $\sum_{\mathrm{score}(u)<\alpha n}p_u\le C/n$ for every prime $q\ge3$, $\ell\ge1$ and instance.
--
--   Differences from the source:
--   - generalization: a constant λ ∈ (0,1/4), depending only on α, chosen with β > α → every λ ∈ (0,1/4) with β > α, constant depending on α and λ; reason: the paper fixes one such λ for each α; the statement holds for each admissible λ and so for the chosen one
-- source:
--   arXiv:2610.01902v2, Claim 4.2, p. 18

import Mathlib
import Definitions.hex_01.hex_ae.Def_StreamDQI_DQIState

set_option autoImplicit false

namespace StreamDQI

/-- **Claim 4.2** (arXiv:2610.01902v2, p. 18). Setting of Section 4.1 (`0 < α < α⋆`,
`λ ∈ (0, 1/4)` with `β > α`, `|Φ⟩ = Π_d |Ψ⟩`). For `u ∈ 𝔽_q^K` let `p_u = |⟨u|V|Φ⟩|²` with
`V|e⟩ = (F_q^{−1})^{⊗K} |G_H e⟩`. Then `∑_{score(u) < α n} p_u ≤ O_α(1/n)`: there is `C` depending
only on `α, λ` with `∑_{score(u) < α n} p_u ≤ C/n` for every prime `q ≥ 3`, `ℓ ≥ 1` and instance. -/
theorem claim_4_2 (α lam : ℝ) (hα : 0 < α) (hα' : α < alphaStar) (hlam : 0 < lam)
    (hlam' : lam < 1 / 4) (hβ : α < betaOf lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q ℓ : ℕ) [Fact q.Prime], 3 ≤ q → 1 ≤ ℓ →
      ∀ S : Fin (q - 1) → Finset (Sym q ℓ), IsInstance S →
        ∑ u ∈ Finset.univ.filter (fun u : Fin (Kdim q ℓ) → ZMod q =>
            (score S u : ℝ) < α * ((q : ℝ) - 1)), pOut lam S u ≤ C / ((q : ℝ) - 1) := by sorry

end StreamDQI
