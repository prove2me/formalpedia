-- Prove2me | Theorems.hex_70.hex_d0.Thm_ConstTimeSurgeryHGP_proposition_9
-- name    : ConstTimeSurgeryHGP.proposition_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:27.677302+00:00
-- url     : https://prove2.me/theorems/70d0e8c3-8a11-5ba5-9650-0627b08ffddd
-- title:
--   Proposition 9: unmeasured vertical toric logicals of $\operatorname{cone}(f[i])$ have distance $\ge d$
-- statement:
--   In the toric setting of Proposition 8 (gadget $g:G_\bullet\to C'_\bullet$ measuring $((b\otimes\mathbf 1_d)\otimes e_l,0)$ with gadget conditions 2-4 and (B15) for $\{b\}^\perp$, $f=g\otimes\mathrm{id}_D$), let $c'\in\ker\partial'_C$ with $c'\notin\operatorname{span}\{b\otimes\mathbf 1_d\}$ and $l\in[d]$. Every degree-1 chain $z$ of $\operatorname{cone}(f)$ homologous to
--
--   $$
--   \bar Z^{\mathrm v}=(0,0,c'\otimes e_l,0)
--   $$
--
--   has Hamming weight $|z|\ge d$.
--
--   These are the vertical logicals that the surgery does not measure; the bound shows that measuring $b\otimes\mathbf 1_d$ does not lower their distance.
--
--   **Formalization Note** $e_l$ is the $l$-th unit vector of $D_0$ (`repCheckVec (Pi.single l 1)`). As for Proposition 8, (B15) for a single $b$ can hold only when $b$ is $0$ or a unit vector.
--
--   Differences from the source:
--   - reading: "$c'_m\in\ker(\partial'_C)/\{b\}$" → $c'\in\ker\partial'_C$ and $c'\notin\operatorname{span}\{b\otimes\mathbf 1_d\}$; reason: the proof considers the logicals not being measured, those outside the span of the measured $b\otimes c$.
--   - reading: "must have distance at least $d$" → every degree-1 chain homologous to $\bar Z^{\mathrm v}$ has weight at least $d$; reason: the proof bounds every representative.
--   - reading: $g[i]^{-1}_1$ in (B15) → the transpose $g[i]_1^{\top}$; reason: its use in (B19) and (B25).
--   - generalization: gadget conditions 2-5 → conditions 2-4; reason: the size bound plays no role in the distance.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Proposition 9, p. 28 (proof eqs. (B22)-(B25)); setting pp. 26-27

import Mathlib
import Definitions.hex_7c.hex_36.Def_ConstTimeSurgeryHGP_Toric

namespace ConstTimeSurgeryHGP

/-- Proposition 9 (arXiv:2603.02157v1, p. 28): in the toric setting of Appendix B, for every
`c′ ∈ ker ∂′_C` outside `span{b ⊗ 1_d}` (the measured logical) and every `l`, every degree-1
chain of `cone(f) = cone(g ⊗ id_D)` homologous to `Z̄^v = (0, 0, c′ ⊗ e_l, 0)` has Hamming weight
at least `d`. -/
theorem proposition_9 {M d : ℕ} (b : Fin M → ZMod 2) {G : BasedComplex}
    (g : ChainMap G (toricCopies M d)) (w : ℕ) (hg : IsToricGadget g b w)
    (hB15 : CondB15 g (orthSubspace fun _ : Fin 1 => b))
    (cp : Fin M × Fin d → ZMod 2) (hcp : (toricCopies M d).IsCycle 1 (bitVec cp))
    (hnot : ∀ s : ZMod 2, cp ≠ s • fun p => b p.1) (l : Fin d)
    (z : (cone (g.tensorId (cycComplex d))).Cell → ZMod 2)
    (hz : (cone (g.tensorId (cycComplex d))).IsBoundary 1
      (z + inclVec (g.tensorId (cycComplex d))
        (tensorVec (bitVec cp) (repCheckVec (Pi.single l 1))))) :
    d ≤ wt z := by sorry

end ConstTimeSurgeryHGP
