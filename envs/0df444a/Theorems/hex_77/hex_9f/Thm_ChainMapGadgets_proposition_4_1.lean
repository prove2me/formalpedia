-- Prove2me | Theorems.hex_77.hex_9f.Thm_ChainMapGadgets_proposition_4_1
-- name    : ChainMapGadgets.proposition_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:29:44.679164+00:00
-- url     : https://prove2.me/theorems/779fa344-82ec-5737-b503-b70dc6b1f369
-- title:
--   Proposition 4.1 — $\Omega_A\Gamma_Z(\gamma_1)=\Gamma_X(\gamma_1)^{\mathsf T}\Omega_B$; in symplectic bases $\Gamma_Z=\Gamma_X^{\mathsf T}$
-- statement:
--   Let $A$, $B$ be CSS codes, $L_Z^Q,L_X^Q\in\mathbb F_2^{k_Q\times n_Q}$ matrices whose rows represent bases of $H_1(Q)$ and of $H^1(Q)=\ker\partial_2^{\mathsf T}/\operatorname{im}\partial_1^{\mathsf T}$ respectively ($Q=A,B$), $\gamma_1\in\mathrm{Hom}_1(B,A)$, and $\Gamma_Z(\gamma_1)\in\mathbb F_2^{k_A\times k_B}$, $\Gamma_X(\gamma_1)\in\mathbb F_2^{k_B\times k_A}$ the induced logical action matrices of (32), (33). With $\Omega_A=L_X^A(L_Z^A)^{\mathsf T}$, $\Omega_B=L_X^B(L_Z^B)^{\mathsf T}$:
--   $$\Omega_A\Gamma_Z(\gamma_1)=\Gamma_X(\gamma_1)^{\mathsf T}\Omega_B\quad(35),$$
--   and if $\Omega_A=I_{k_A}$ and $\Omega_B=I_{k_B}$, then $\Gamma_Z(\gamma_1)=\Gamma_X(\gamma_1)^{\mathsf T}$ (36).
--
--   Differences from the source:
--   - reading: rows of $L_X^Q$ are "representatives of X-type logical operators" (p. 9) → rows of $L_X^Q$ represent a basis of $H^1(Q)$; reason: Eq. (33) asserts a unique $\Gamma_X$, which needs a basis; Section 2.1 and Appendix B.3 fix such bases
--   - encoding: $\Gamma_Z(\gamma_1)$, $\Gamma_X(\gamma_1)$ "the unique matrix" of (32), (33) → a solution of (32), resp. (33), chosen when one exists ($0$ otherwise); reason: under the hypotheses the solution exists and is unique, so this is the paper's matrix
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Proposition 4.1, p. 9

import Mathlib
import Definitions.hex_96.hex_de.Def_ChainMapGadgets_LogicalAction

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- **Proposition 4.1** (arXiv:2607.02482v1, Proposition 4.1, p. 9). Let `γ₁ ∈ Hom₁(B, A)` and
let `Γ_Z(γ₁) ∈ 𝔽₂^{k_A × k_B}`, `Γ_X(γ₁) ∈ 𝔽₂^{k_B × k_A}` be the induced logical Z- and X-action
matrices (32)-(33) in the chosen logical bases. Define `Ω_A := L_X^A (L_Z^A)ᵀ`,
`Ω_B := L_X^B (L_Z^B)ᵀ`. Then `Ω_A Γ_Z(γ₁) = Γ_X(γ₁)ᵀ Ω_B` (35). In particular, if
`Ω_A = I_{k_A}` and `Ω_B = I_{k_B}`, then `Γ_Z(γ₁) = Γ_X(γ₁)ᵀ` (36).

Logical bases: the rows of `L_Z^Q` represent a basis of `H₁(Q)` and the rows of `L_X^Q` a basis of
`H¹(Q) = ker ∂₂ᵀ / im ∂₁ᵀ` (both with `k_Q` rows), which makes `Γ_Z`, `Γ_X` of (32)-(33)
exist and be unique. -/
theorem proposition_4_1 (A B : CSSCode) {kA kB : ℕ}
    (LZA LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LZB LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (hLZA : IsZLogicalBasis A LZA) (hLXA : IsXLogicalBasis A LXA)
    (hLZB : IsZLogicalBasis B LZB) (hLXB : IsXLogicalBasis B LXB)
    (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) (hγ1 : γ1 ∈ Hom1 B A) :
    Omega A LXA LZA * GammaZ B A LZA LZB γ1 = (GammaX B A LXA LXB γ1)ᵀ * Omega B LXB LZB ∧
      (Omega A LXA LZA = 1 → Omega B LXB LZB = 1 →
        GammaZ B A LZA LZB γ1 = (GammaX B A LXA LXB γ1)ᵀ) := by sorry

end ChainMapGadgets
