-- Prove2me | Theorems.hex_8e.hex_14.Thm_QMAQCMASpecForr_lemma_12_14
-- name    : QMAQCMASpecForr.lemma_12_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:22.981234+00:00
-- url     : https://prove2.me/theorems/8e14c066-97cd-549b-b4f3-3d014d94036c
-- title:
--   Lemma 12.14 (corrected: K_x = Z̃^{1−x}X̃^x in (97)) (p. 69): replacing the S-register operators changes the post-query state by ≤ 2^{2nT} max ‖(B − B′)|init_S⟩‖
-- statement:
--   For two families $B_{\mathbf x,\mathbf y,\mathbf b}$, $B'_{\mathbf x,\mathbf y,\mathbf b}$ of operators on the $S$ register and $|\psi_B\rangle=\sum_{\mathbf y,\mathbf b}[(A_{\mathbf y,\mathbf b})_A\otimes(\sum_{\mathbf x}(K_{\mathbf x})_{\mathbf y,\mathbf b}\otimes B_{\mathbf x,\mathbf y,\mathbf b})]A|0\rangle_A|\mathrm{init}\rangle_{US}$ (171), $|\psi_{B'}\rangle$ likewise: for all suitably large $n$, $\||\psi_B\rangle-|\psi_{B'}\rangle\|\le2^{2nT}\max_{\mathbf x,\mathbf y,\mathbf b}\|(B_{\mathbf x,\mathbf y,\mathbf b}-B'_{\mathbf x,\mathbf y,\mathbf b})|\mathrm{init}_S\rangle\|$ (172).
--
--   Differences from the source:
--   - reading: 'for all suitably large n' → there is n_0, uniform in l, T, the algorithm and the families, with the bound for all n >= n_0; reason: standing convention (p. 69, 84)
--   - encoding: max_{x,y,b} ||(B - B')|init_S>|| → any m bounding every ||(B - B')|init_S>||; reason: equivalent (take m = the maximum)
--   - correction: (97): K_x = (Z~^{1-x} + X~^x) → K_0 = Z~, K_1 = X~ (the product Z~^{1-x} X~^x); reason: evidence: only the product makes (97) equal to (92), which has Z~ (x)E_0 + X~ (x)E_1
--   - reading: products prod_{i=1}^{|b|} of the per-query factors (Section 5.1: i = 1 leftmost) → ordered as the queries act (the factor of the first query rightmost); reason: the order for which (99) is the expansion of (96); factors on the same U_y anticommute, so the order matters
--   - encoding: the algorithm's unitary A → a unitary matrix on {0,1} x {0,1}^n x W, W finite; reason: Part IV, p. 54
-- source:
--   arXiv:2511.09551v2, Lemma 12.14, p. 69

import Mathlib
import Definitions.hex_ba.hex_53.Def_QMAQCMASpecForr_Purify

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 12.14** (arXiv:2511.09551v2, p. 69). For two families `B_{𝐱,𝐲,𝐛}`, `B′_{𝐱,𝐲,𝐛}` of
operators on the `S` register and the states `|ψ_B⟩`, `|ψ_{B′}⟩` of (171), for all suitably large
`n`, `‖|ψ_B⟩ − |ψ_{B′}⟩‖ ≤ 2^{2nT} max_{𝐱,𝐲,𝐛} ‖(B_{𝐱,𝐲,𝐛} − B′_{𝐱,𝐲,𝐛})|init_S⟩‖` (172). -/
theorem lemma_12_14 :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (ℓ T : ℕ), 1 ≤ ℓ →
      ∀ (W : Type) [Fintype W] [DecidableEq W] [Inhabited W]
        (A : Matrix (Reg n W) (Reg n W) ℂ), A ∈ Matrix.unitaryGroup (Reg n W) ℂ →
        ∀ (B B' : SFamily n ℓ T) (m : ℝ),
          (∀ y b x, vnorm ((B y b x - B' y b x) *ᵥ initS n ℓ) ≤ m) →
          vnorm (psiB A B - psiB A B') ≤ (2 : ℝ) ^ (2 * n * T) * m := by sorry

end QMAQCMASpecForr
