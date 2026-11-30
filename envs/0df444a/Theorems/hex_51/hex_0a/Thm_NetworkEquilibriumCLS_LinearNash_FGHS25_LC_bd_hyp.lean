-- Prove2me | Theorems.hex_51.hex_0a.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_bd_hyp
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.LC.bd_hyp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:09.7012+00:00
-- url     : https://prove2.me/theorems/510a1494-87cb-553c-916d-65451b82b249
-- title:
--   Dirty-flag gate of a slot of the robust mesa circuit
-- statement:
--   Throughout, $C=$ `tlBuild n m Γ B` is the robust truncated-linear mesa circuit of the definition file `NetworkEquilibriumCLS_LinearNash_FGHS25TL`. For a perturbation $\pi:\mathbb N\to\mathbb R$ and input $y\in\mathbb R^2$, $V_v=$ `tv C π y v` is the value of variable $v$ when gate $k$ (variable $k+2$) is evaluated as $T_{[0,1]}(\alpha x_l+\beta x_r+\gamma+\pi_k)$, with $T_{[0,1]}(t)=\max(0,\min(1,t))$ written `clip`. The circuit has four slots $\sigma\in\{0,1,2,3\}$ of length $SL$, slot $\sigma$ starting at variable $2+\sigma\,SL$; $B$ is a well-formed Boolean circuit with $w=B.n\ge1$ input wires and $n\ge1$.
--
--   **Statement (dirty-flag gate).** For every slot $\sigma<4$ and every input $y$, the gate at variable $2+\sigma SL+2XL$ computes the combined dirty flag of the two extraction blocks:
--   $$V_{2+\sigma SL+2XL}=T_{[0,1]}\Big(V_{2+\sigma SL+XL-2}+V_{2+\sigma SL+2XL-2}-\tfrac18+\pi_{\sigma SL+2XL}\Big).$$
--   Here $V_{2+\sigma SL+XL-2}$ and $V_{2+\sigma SL+2XL-2}$ are the last accumulator variables (dirty flags) of the two bit-extraction blocks. This lemma reads off the gate equation from the explicit gate list `tlBuild`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Lemma 5.1 (p.32), construction in Sections 5.1-5.3 (p.34-44). Sub-lemma of the formalized proof of Lemma 5.1 (own decomposition of the construction).

import Mathlib
import Definitions.hex_e7.hex_76.Def_NetworkEquilibriumCLS_LinearNash_FGHS25TL
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
import Definitions.hex_7d.hex_c9.Def_NetworkEquilibriumCLS_LinearNash_Quadratics

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

theorem bd_hyp (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (σ : ℕ) (hσ : σ < 4) (y : Fin 2 → ℝ) :
    tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + 2 * XL n) =
      clip (1 * tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + XL n - 2) +
        1 * tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + 2 * XL n - 2) + (-1 / 8) +
        π (σ * SL n m B + 2 * XL n)) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC
