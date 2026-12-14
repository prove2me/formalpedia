-- Prove2me | Theorems.hex_9b.hex_55.Thm_ChainMapGadgets_proposition_A_1
-- name    : ChainMapGadgets.proposition_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:27:35.34505+00:00
-- url     : https://prove2.me/theorems/9b556e95-61ee-5d83-b71b-4eddd62f47f8
-- title:
--   Proposition A.1 — block-triangular form of $\mathrm{Hom}_1(B,A)$ and $\dim\mathrm{Hom}_1=r_Z^Ar_Z^B+k_B(r_Z^A+k_A)+r_X^Bn_A$
-- statement:
--   Let $A$, $B$ be CSS codes. (a) For every choice of decompositions $C_1^A=B_1^A\oplus L^A\oplus T^A$, $C_1^B=B_1^B\oplus L^B\oplus T^B$ (64) with $B_1=\operatorname{im}\partial_2$ and $Z_1=\ker\partial_1=B_1\oplus L$, a matrix $\gamma_1$ lies in $\mathrm{Hom}_1(B,A)$ if and only if, in the block coordinates (rows $B_1^A,L^A,T^A$, columns $B_1^B,L^B,T^B$), the blocks $\gamma_{1,LB}$, $\gamma_{1,TB}$, $\gamma_{1,TL}$ vanish (65); equivalently $\gamma_1(B_1^B)\subseteq B_1^A\oplus T^A$, $\gamma_1(B_1^B)\subseteq B_1^A\oplus L^A$ and $\gamma_1(L^B)\subseteq B_1^A\oplus L^A$. (b) $\dim\mathrm{Hom}_1(B,A)=r_Z^Ar_Z^B+k_B(r_Z^A+k_A)+r_X^Bn_A$ (66), with the check ranks $r_Z^Q=\dim\operatorname{im}\partial_2^Q$, $r_X^Q=\operatorname{rank}\partial_1^Q$ and $k_Q=\dim H_1(Q)$.
--
--   Differences from the source:
--   - reading: $r_Z^Q$, $r_X^Q$ (Section 2.1: numbers of Z- and X-checks) → in (66) the check ranks $\dim\operatorname{im}\partial_2^Q$ and $\operatorname{rank}H_X^Q$; reason: Proposition A.1 redefines them as check ranks below (66); with redundant checks the row counts would make (66) false
--   - encoding: decomposition (64) and vanishing blocks of (65) → submodules $L$, $T$ with $B_1\cap L=0$, $B_1+L=Z_1$, $Z_1\oplus T=C_1$; block $\gamma_{1,XY}=\pi_X\gamma_1|_Y$ vanishes iff $\gamma_1(Y)\subseteq\ker\pi_X$, the sum of the two other row summands; reason: same condition, stated without choosing bases of the summands
--   - encoding: $k_Q$ → $\dim H_1(Q)$ (finrank of the quotient); reason: the paper's $k$, the number of logical qubits
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Proposition A.1, p. 29

import Mathlib
import Definitions.hex_fa.hex_b5.Def_ChainMapGadgets_ChainMap

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- **Proposition A.1** (arXiv:2607.02482v1, Proposition A.1, p. 29). Choose decompositions
`C₁^A = B₁^A ⊕ L^A ⊕ T^A`, `C₁^B = B₁^B ⊕ L^B ⊕ T^B` (64) with `B₁ = im ∂₂` and
`Z₁ = ker ∂₁ = B₁ ⊕ L`. Then `γ₁ ∈ Hom₁(B, A)` iff, in the corresponding block coordinates
(rows `B₁^A, L^A, T^A`, columns `B₁^B, L^B, T^B`), `γ₁` is block upper triangular (65):
the blocks `γ_{1,LB}`, `γ_{1,TB}`, `γ_{1,TL}` vanish. Therefore
`dim Hom₁(B, A) = r_Z^A r_Z^B + k_B (r_Z^A + k_A) + r_X^B n_A` (66), where
`r_Z^Q := dim im ∂₂^Q` and `r_X^Q := rank ∂₁^Q` are check ranks.

Encoding. A decomposition is given by submodules `L`, `T` with `B₁ ∩ L = 0`, `B₁ + L = Z₁` and
`Z₁ ⊕ T = C₁` (every such choice is quantified). The block `γ_{1,XY}` is `π_X ∘ γ₁ ∘ ι_Y` with
`π_X` the projection of (64) onto `X`; it vanishes iff `γ₁(Y) ⊆ ker π_X`, the sum of the other two
summands. So `γ_{1,LB} = 0 ↔ γ₁(B₁^B) ⊆ B₁^A ⊕ T^A`, `γ_{1,TB} = 0 ↔ γ₁(B₁^B) ⊆ B₁^A ⊕ L^A`,
`γ_{1,TL} = 0 ↔ γ₁(L^B) ⊆ B₁^A ⊕ L^A`. In (66), `r_Z^Q = finrank (im H_Zᵀ)`,
`r_X^Q = rank H_X`, `k_Q = finrank H₁(Q)`, `n_A` the number of qubits of `A`. -/
theorem proposition_A_1 (A B : CSSCode) :
    (∀ (LA TA : Submodule (ZMod 2) (Fin A.n → ZMod 2))
        (LB TB : Submodule (ZMod 2) (Fin B.n → ZMod 2)),
        Disjoint A.boundaries LA → A.boundaries ⊔ LA = A.cycles → IsCompl A.cycles TA →
        Disjoint B.boundaries LB → B.boundaries ⊔ LB = B.cycles → IsCompl B.cycles TB →
        ∀ γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2),
          γ1 ∈ Hom1 B A ↔
            (B.boundaries.map (mulVecLin γ1) ≤ A.boundaries ⊔ TA ∧
              B.boundaries.map (mulVecLin γ1) ≤ A.boundaries ⊔ LA ∧
              LB.map (mulVecLin γ1) ≤ A.boundaries ⊔ LA)) ∧
      Module.finrank (ZMod 2) (Hom1 B A) =
        Module.finrank (ZMod 2) A.boundaries * Module.finrank (ZMod 2) B.boundaries +
          Module.finrank (ZMod 2) B.H1 *
            (Module.finrank (ZMod 2) A.boundaries + Module.finrank (ZMod 2) A.H1) +
          B.HX.rank * A.n := by sorry

end ChainMapGadgets
