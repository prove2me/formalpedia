-- Prove2me | Theorems.hex_a8.hex_41.Thm_AdvFTQC_HomProduct_corollary_A_4
-- name    : AdvFTQC.HomProduct.corollary_A_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T07:26:41.950477+00:00
-- url     : https://prove2.me/theorems/a8413373-bcc3-5c2b-a117-c2cb9db79707
-- title:
--   Corollary A.4 (corrected: parity-check shape) — the homological product sits inside the subsystem product's cosets with induced isomorphisms, so $d_X\ge d'_X$ and $d_Z\ge d'_Z$
-- statement:
--   Let $F=\mathbb F_q$ be a finite field of characteristic 2 and $u\in\mathbb N$. For $i\in[u]$ let $C^i=(\ker H^i_X,\ker H^i_Z)$ be a CSS non-subsystem code whose parity-check matrices $H^i_X,H^i_Z\in F^{R_i\times N_i}$ have full rank (Definition A.2). Let $C=(C_X,C_Z)$ be their single-sector homological product and $C'=(C'_X,C'_Z)=(\bigotimes_iC^i_X,\bigotimes_iC^i_Z)$ their subsystem product. Then:
--
--   1. $C_X\subseteq C'_X+C'^\perp_Z$, and this inclusion induces a well-defined map $C_X/C_Z^\perp\to(C'_X+C'^\perp_Z)/C'^\perp_Z$ (i.e. every $v\in C_X\cap C_Z^\perp$ lies in $C'^\perp_Z$), which is an isomorphism;
--   2. $C_Z\subseteq C'_Z+C'^\perp_X$, and this inclusion induces a well-defined map $C_Z/C_X^\perp\to(C'_Z+C'^\perp_X)/C'^\perp_X$, which is an isomorphism;
--   3. $d_X\ge d'_X$ and $d_Z\ge d'_Z$, where $d_X,d_Z$ and $d'_X,d'_Z$ are the X- and Z-distances (Definition 3.8) of $C$ and $C'$, valued in $\mathbb N\cup\{\infty\}$.
--
--   Differences from the source:
--   - correction: parity-check matrices $H^i_X,H^i_Z\in\mathbb F_q^{\ell_i\times n_i}$ of full rank "so that $\dim(C^i_X)=\ell_i=\dim(C^i_Z)$" (Definition A.2) → $H^i_X,H^i_Z\in F^{R_i\times N_i}$ with a shared finite row set $R_i$ and rank $|R_i|$; reason: a full-rank $\ell_i\times n_i$ matrix has kernel dimension $n_i-\ell_i$ (e.g. $\ell_i=1$, $n_i=3$), so the intended shape is $(n_i-\ell_i)\times n_i$, which the shared row set covers; no intended instance is excluded.
--   - encoding: $u\in\mathbb N$, $[u]$, coordinates $[n_i]$, "$[[n_i,k_i]]_q$" → `Fin u`, finite coordinate types `N i`, $k_i$ not named; $\mathbb F_q$ of characteristic 2 → `[Field F] [Fintype F] [CharP F 2]`; reason: relabelling, and $k_i$ carries no hypothesis; same instances.
--   - encoding: "inclusions … that induce isomorphisms" → existence of the inclusion proof, existence of the proof that the inclusion maps $C_X\cap C_Z^\perp$ into $C'^\perp_Z$ (resp. $C_Z\cap C_X^\perp$ into $C'^\perp_X$), and bijectivity of the induced `Submodule.mapQ`; quotients $C_X/C_Z^\perp$, $C_Z/C_X^\perp$ formed modulo the intersections with $C_Z^\perp$, $C_X^\perp$; reason: this is what "induces an isomorphism" means; for the homological product $C_Z^\perp\subseteq C_X$ and $C_X^\perp\subseteq C_Z$, so the quotients are the paper's.
--   - encoding: distances → `ℕ∞`-valued infima, $\min\emptyset=\infty$; reason: Definition 3.8's convention.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Corollary A.4, p. 130

import Mathlib
import Definitions.hex_5e.hex_bc.Def_AdvFTQC_HomProduct_CSSCodes
import Definitions.hex_4c.hex_61.Def_AdvFTQC_HomProduct_HomologicalProduct

namespace AdvFTQC.HomProduct

/-- Corollary A.4 (arXiv:2608.16857v2, p. 130). Let `F = 𝔽_q` have characteristic 2 and, for
`i ∈ [u]`, let `Cⁱ = (ker Hⁱ_X, ker Hⁱ_Z)` be a CSS non-subsystem code with full-rank
parity-check matrices. Let `C = (C_X, C_Z)` be their homological product and
`C' = (C'_X, C'_Z)` their subsystem product. Then `C_X ⊆ C'_X + C'_Z^⊥` and
`C_Z ⊆ C'_Z + C'_X^⊥`, these inclusions induce well-defined maps
`C_X / C_Z^⊥ → (C'_X + C'_Z^⊥) / C'_Z^⊥` and `C_Z / C_X^⊥ → (C'_Z + C'_X^⊥) / C'_X^⊥` (that is,
`C_Z^⊥ ⊆ C'_Z^⊥` and `C_X^⊥ ⊆ C'_X^⊥` on `C_X`, resp. `C_Z`), and these maps are isomorphisms.
In particular `d_X ≥ d'_X` and `d_Z ≥ d'_Z`. -/
theorem corollary_A_4 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (u : ℕ)
    {N R : Fin u → Type*} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (R i)]
    (HX : ∀ i, Matrix (R i) (N i) F) (HZ : ∀ i, Matrix (R i) (N i) F)
    (hH : ∀ i, IsHomProductFactor (HX i) (HZ i)) :
    (∃ hX : (homologicalProduct HX HZ).CX ≤
          (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CX ⊔
            AdvFTQC.Codes.dual (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CZ,
        ∃ hq : (AdvFTQC.Codes.dual (homologicalProduct HX HZ).CZ).comap
              (homologicalProduct HX HZ).CX.subtype ≤
            ((AdvFTQC.Codes.dual (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CZ).comap
              ((CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CX ⊔
                AdvFTQC.Codes.dual (CSSCode.subsystemProduct fun i =>
                  parityCheckCode (HX i) (HZ i)).CZ).subtype).comap
              (Submodule.inclusion hX),
          Function.Bijective (Submodule.mapQ _ _ (Submodule.inclusion hX) hq)) ∧
    (∃ hZ : (homologicalProduct HX HZ).CZ ≤
          (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CZ ⊔
            AdvFTQC.Codes.dual (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CX,
        ∃ hq : (AdvFTQC.Codes.dual (homologicalProduct HX HZ).CX).comap
              (homologicalProduct HX HZ).CZ.subtype ≤
            ((AdvFTQC.Codes.dual (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CX).comap
              ((CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).CZ ⊔
                AdvFTQC.Codes.dual (CSSCode.subsystemProduct fun i =>
                  parityCheckCode (HX i) (HZ i)).CX).subtype).comap
              (Submodule.inclusion hZ),
          Function.Bijective (Submodule.mapQ _ _ (Submodule.inclusion hZ) hq)) ∧
    (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).xDistance ≤
      (homologicalProduct HX HZ).xDistance ∧
    (CSSCode.subsystemProduct fun i => parityCheckCode (HX i) (HZ i)).zDistance ≤
      (homologicalProduct HX HZ).zDistance := by sorry

end AdvFTQC.HomProduct
