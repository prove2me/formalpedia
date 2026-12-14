-- Prove2me | Theorems.hex_64.hex_90.Thm_ZSZLPCodes_eq22_ogs_basis
-- name    : ZSZLPCodes.eq22_ogs_basis
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:09.857845+00:00
-- url     : https://prove2.me/theorems/64908ce2-8f20-5d30-8b3d-ae52a7a4a8af
-- title:
--   Section 3.2, Eq. (22) (corrected: seed codewords $(1,b^{-1}a)$, $(1,cd^{-1})$ of (87)) — systematic symplectic logical basis and $k=\ell$
-- statement:
--   Let $G$ be a finite group of order $\ell$, $a,c\in\mathbb F_2[G]$ and $b,d$ units of $\mathbb F_2[G]$, and let $H_X,H_Z$ be the code (1) with $A=L[a]$, $B=L[b]$, $C=R[c]$, $D=R[d]$. For $g\in G$ let
--   $$z_g=(g,\ 0,\ b^{-1}a\,g,\ 0,\ 0),\qquad x_g=(g,\ g\,c\,d^{-1},\ 0,\ 0,\ 0)$$
--   be the rows of $L_Z$ and $L_X$ in (22). Then
--
--   1. $H_{\mathrm{left}}$ and $H_{\mathrm{right}}$ have rank $\ell$, $H_X$ and $H_Z$ have rank $2\ell$, and $k=\ell$;
--   2. $z_g\in\ker H_X$ and $x_g\in\ker H_Z$ for every $g$;
--   3. $L_ZL_X^{T}=\mathbb 1$: $\langle z_g,x_h\rangle=1$ if $g=h$ and $0$ otherwise;
--   4. for every nonzero $\alpha\in\mathbb F_2^{G}$, $\sum_g\alpha_gz_g\notin\mathrm{rs}\,H_Z$ and $\sum_g\alpha_gx_g\notin\mathrm{rs}\,H_X$, so the rows of $L_Z$ (resp. $L_X$) represent $\ell$ linearly independent nontrivial logical classes.
--
--   Differences from the source:
--   - generalization: G a ZSZ group (candidate codes with invertible trinomials b, d) → every finite group G and arbitrary a, c with b, d units; reason: the argument uses only invertibility of b and d; the paper's codes are instances
--   - correction: (87): v_L^sys = ā b̄⁻¹ = b⁻¹a and v_R^sys = c d⁻¹ → the rows z_g = (g, 0, b⁻¹a g, 0, 0) and x_g = (g, g c d⁻¹, 0, 0, 0), i.e. the seed codewords (1, b⁻¹a), (1, c d⁻¹) stated after (87); reason: notation: ā b̄⁻¹ ≠ b⁻¹a in general; by (83) the row of L[v] at g is v̄ g, and the antipode of ā b̄⁻¹ is b⁻¹a, so (22) is the stated vectors; no case is excluded
--   - encoding: ℓ linearly independent nontrivial logical classes; L_Z L_Xᵀ = 1 → every nonzero combination lies outside the row space; ∀ g h, z_g ⬝ᵥ x_h = δ_{gh}; reason: Lean convention; same content
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Section 3.2, eqs. (21)–(22), pp. 20–21; Appendix C.4, eqs. (83)–(87), pp. 56–57

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock
import Definitions.hex_2c.hex_1d.Def_ZSZLPCodes_LPCode
import Definitions.hex_fe.hex_0f.Def_ZSZLPCodes_OGSGenerators

open Matrix

namespace ZSZLPCodes

/-- arXiv:2607.27644v1, Section 3.2, eq. (22) (pp. 20–21), for every finite group `G`: if `b` and
`d` are units of `F₂[G]`, then for the code (1) with `A = L[a], B = L[b], C = R[c], D = R[d]`:
(i) `H_left`, `H_right` have rank `ℓ = |G|`, `H_X`, `H_Z` have rank `2ℓ` and `k = ℓ`;
(ii) the rows `z_g = (g, 0, b⁻¹a g, 0, 0)` of `L_Z` lie in `ker H_X` and the rows
`x_g = (g, g c d⁻¹, 0, 0, 0)` of `L_X` lie in `ker H_Z`; (iii) `L_Z L_Xᵀ = 1`;
(iv) no nonzero combination of the rows of `L_Z` lies in `rs H_Z`, and none of the rows of `L_X`
lies in `rs H_X`. -/
theorem eq22_ogs_basis {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (a c : GA G) (b d : (GA G)ˣ) :
    ((Hleft a b).rank = Fintype.card G ∧ (Hright c d).rank = Fintype.card G ∧
        (lpHX a b c d).rank = 2 * Fintype.card G ∧ (lpHZ a b c d).rank = 2 * Fintype.card G ∧
        cssDim (lpHX a b c d) (lpHZ a b c d) = Fintype.card G) ∧
      (∀ g : G, lpHX a b c d *ᵥ ogsZ a b g = 0 ∧ lpHZ a b c d *ᵥ ogsX c d g = 0) ∧
      (∀ g h : G, ogsZ a b g ⬝ᵥ ogsX c d h = if g = h then 1 else 0) ∧
      (∀ α : G → ZMod 2, α ≠ 0 →
        (∑ g, α g • ogsZ a b g) ∉ rowSpace (lpHZ a b c d) ∧
          (∑ g, α g • ogsX c d g) ∉ rowSpace (lpHX a b c d)) := by sorry

end ZSZLPCodes
