-- Prove2me | Theorems.hex_93.hex_37.Thm_AdvFTQC_Codes_proposition_3_9
-- name    : AdvFTQC.Codes.proposition_3_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T07:25:57.224811+00:00
-- url     : https://prove2.me/theorems/9337072f-c957-5647-96c4-2f60fff60e5f
-- title:
--   Proposition 3.9 — Künneth formula for subsystem products of non-subsystem CSS codes ([GG25b])
-- statement:
--   Let $u\in\mathbb N$ and let $C^i=(C^i_X,C^i_Z)$, $i\in[u]$, be CSS non-subsystem codes over a finite field $F=\mathbb F_q$, that is, $(C^i_X)^\perp\subseteq C^i_Z$, with coordinate sets $N_i$. Let $C=(C_X,C_Z)=\bigotimes_iC^i$ be their subsystem product. If $C^i$ has dimension $k_i$, then $C$ is a subsystem code of dimension $k=\prod_ik_i$. Moreover there is a linear isomorphism
--   $$\bigotimes_{i}\big(C^i_Z/C^{i\perp}_X\big)\xrightarrow{\ \sim\ }(C_Z+C_X^\perp)/C_X^\perp$$
--   which maps $\bigotimes_i(a_i+C^{i\perp}_X)$ to $\bigotimes_ia_i+C_X^\perp$ for all codewords $a_i\in C^i_Z$. (In particular $\bigotimes_ia_i\in C_Z+C_X^\perp$.)
--
--   Differences from the source:
--   - encoding: $u\in\mathbb N$, index set $[u]$ → an arbitrary finite index type `ι`, possibly empty; reason: the statement is invariant under relabelling, and every finite set is in bijection with some $[u]$, $u\in\mathbb N$ (including $u=0$); same instances.
--   - encoding: lengths $n_i$ with coordinates $[n_i]$ → finite coordinate types `Nᵢ i`, so the product has coordinates `∀ i, Nᵢ i`; reason: relabelling of coordinates; same instances.
--   - encoding: the quotients $C^i_Z/C^{i\perp}_X$ and $(C_Z+C_X^\perp)/C_X^\perp$ → Mathlib quotients of the submodules `C^i_Z` and `C_Z ⊔ C_X^⊥` by the preimages of `C^{i⊥}_X` and `C_X^⊥`; the tensor product of the quotients → `PiTensorProduct`; the isomorphism is the linear equivalence `e`, written in the direction opposite to the paper's $\cong$; reason: the isomorphism is the same map, and its inverse is the paper's direction; same instances.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Proposition 3.9 (quoted from [GG25b]), p. 22

import Mathlib
import Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode
import Definitions.hex_98.hex_2a.Def_AdvFTQC_Codes_CSSSubsystemCode

namespace AdvFTQC.Codes

/-- **Proposition 3.9** ([GG25b]; arXiv:2608.16857v2, p. 22). For `u ∈ ℕ` (here an arbitrary
finite index type `ι`, possibly empty), let `Cⁱ = (Cⁱ_X, Cⁱ_Z)` be non-subsystem CSS codes over
`F_q` and let `C = (C_X, C_Z) = ⊗ᵢ Cⁱ` be the subsystem product. If each `Cⁱ` has dimension
`kᵢ`, then `C` has dimension `k = ∏ᵢ kᵢ`, and there is an isomorphism
`(C_Z + C_X^⊥)/C_X^⊥ ≅ ⊗ᵢ (Cⁱ_Z / (Cⁱ_X)^⊥)` which maps `⊗ᵢ (aᵢ + (Cⁱ_X)^⊥)` to
`⊗ᵢ aᵢ + C_X^⊥` for all codewords `aᵢ ∈ Cⁱ_Z`. The isomorphism `e` below goes from the tensor
product of quotients to `(C_Z + C_X^⊥)/C_X^⊥`. -/
theorem proposition_3_9 {F : Type*} [Field F] [Fintype F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Nᵢ : ι → Type*} [∀ i, Fintype (Nᵢ i)]
    (C : ∀ i, CSSCode F (Nᵢ i)) (hC : ∀ i, (C i).IsNonSubsystem) :
    (CSSCode.subsystemProduct C).dimension = ∏ i, (C i).dimension ∧
    ∃ e : PiTensorProduct F (fun i => ↥(C i).CZ ⧸ (dual (C i).CX).comap (C i).CZ.subtype) ≃ₗ[F]
        (↥((CSSCode.subsystemProduct C).CZ ⊔ dual (CSSCode.subsystemProduct C).CX) ⧸
          (dual (CSSCode.subsystemProduct C).CX).comap
            ((CSSCode.subsystemProduct C).CZ ⊔ dual (CSSCode.subsystemProduct C).CX).subtype),
      ∀ (a : ∀ i, Nᵢ i → F) (ha : ∀ i, a i ∈ (C i).CZ),
        ∃ h : tensorVec a ∈
            (CSSCode.subsystemProduct C).CZ ⊔ dual (CSSCode.subsystemProduct C).CX,
          e (PiTensorProduct.tprod F (fun i => Submodule.Quotient.mk ⟨a i, ha i⟩)) =
            Submodule.Quotient.mk ⟨tensorVec a, h⟩ := by sorry

end AdvFTQC.Codes
