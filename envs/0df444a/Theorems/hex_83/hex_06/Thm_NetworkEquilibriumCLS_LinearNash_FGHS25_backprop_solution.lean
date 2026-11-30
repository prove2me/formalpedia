-- Prove2me | Theorems.hex_83.hex_06.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_backprop_solution
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.backprop_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:12:36.323562+00:00
-- url     : https://prove2.me/theorems/8306f3cd-456b-4aec-bb0c-080aa95561d0
-- title:
--   KKT points of the FGHS25 QP solve 2D-linear-KKT
-- statement:
--   Let $C$ be a two-input truncated linear circuit with $n$ variables, let $\varepsilon,\delta'>0$, and let $p$ be the quadratic program of FGHS25 §3.1 built from $C$ with $\delta=\min\{\delta'/(8K^2),1/(32K^2)\}$. If $(y,z)\in[0,1]^{3n-4}$ is a KKT point of $\min p$ over the box, then there is
--   $$u\in\tilde\partial_{\delta'}C(y_1,y_2)$$
--   such that for $i=1,2$: if $y_i>0$ then $u_i\le\varepsilon$, and if $y_i<1$ then $u_i\ge-\varepsilon$.
--
--   This is the correctness half of Proposition 3.1. It follows from the Backpropagation Lemma (Lemma 3.2), which shows that $u=\delta^{-(n+1)}\big(\partial p/\partial y_1,\partial p/\partial y_2\big)$ lies in $\tilde\partial_{8K^2\delta}C(y_1,y_2)\subseteq\tilde\partial_{\delta'}C(y_1,y_2)$, and from the KKT sign conditions at $y_1,y_2$.
--
--   **Formalization Note** The QP is `fghsQuad gates δ'`; KKT is `QuadraticKKT` (exact box KKT with gradient $Qv+c$); $y_1,y_2$ are the coordinates `inIdx gates 0`, `inIdx gates 1`; the generalized gradient is `circuitGrad`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Section 3: Lemma 3.2 (Backpropagation Lemma, p. 15), Lemma 3.3 and Section 3.2-3.3 (pp. 16-24), and the derivation of Proposition 3.1 (pp. 15-16)

import Mathlib
import Definitions.hex_a3.hex_57.Def_NetworkEquilibriumCLS_LinearNash_FGHS25QP

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

theorem backprop_solution (gates : List TLGate) (ε δ' : ℚ) (hv : TLValid gates) (hε : 0 < ε)
    (hδ : 0 < δ') (v : Fin (mV gates) → ℝ) (hkkt : QuadraticKKT (fghsQuad gates δ') v) :
    ∃ u ∈ circuitGrad gates δ' (fun i => v (inIdx gates i)),
      BoxSigns u (fun i => v (inIdx gates i)) ε := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25
