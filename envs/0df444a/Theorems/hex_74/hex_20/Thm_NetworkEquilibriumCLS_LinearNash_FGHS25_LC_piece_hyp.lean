-- Prove2me | Theorems.hex_74.hex_20.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_piece_hyp
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.LC.piece_hyp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:11.681182+00:00
-- url     : https://prove2.me/theorems/74206c24-2e77-56d8-a6a8-0caf37715dc8
-- title:
--   Piece-section gate equations of a slot of the robust mesa circuit
-- statement:
--   Throughout, $C=$ `tlBuild n m Γ B` is the robust truncated-linear mesa circuit of the definition file `NetworkEquilibriumCLS_LinearNash_FGHS25TL`. For a perturbation $\pi:\mathbb N\to\mathbb R$ and input $y\in\mathbb R^2$, $V_v=$ `tv C π y v` is the value of variable $v$ when gate $k$ (variable $k+2$) is evaluated as $T_{[0,1]}(\alpha x_l+\beta x_r+\gamma+\pi_k)$, with $T_{[0,1]}(t)=\max(0,\min(1,t))$ written `clip`. The circuit has four slots $\sigma\in\{0,1,2,3\}$ of length $SL$, slot $\sigma$ starting at variable $2+\sigma\,SL$; $B$ is a well-formed Boolean circuit with $w=B.n\ge1$ input wires and $n\ge1$.
--
--   **Statement (piece-section gates).** For every slot $\sigma<4$ and input $y$, the values $V$ satisfy the gate equations `PieceHyp` of the piece section of slot $\sigma$. The section starts at $P=2+\sigma SL+P_0$. The two data-block outputs are at $S_0=2+\sigma SL+D_0+6m+1$ and $S_1=S_0+6m+2$. The residuals are $v_0=2+\sigma SL+XL-1$ and $v_1=2+\sigma SL+2XL-1$, the dirty flag is at $2+\sigma SL+2XL$, and the height bits are the wire variables of the outputs `B.outs[k]`.
--
--   The piece section consists of the centre value, the four steep pieces, the rescaling gates, the minimum chain and the output gate. This lemma identifies all of its gates in `tlBuild`.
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

theorem piece_hyp (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (σ : ℕ) (hσ : σ < 4) (y : Fin 2 → ℝ) :
    PieceHyp n m (Γ : ℝ) (tv (tlBuild n m Γ B) π y) (2 + σ * SL n m B + P0 n m B)
      (2 + σ * SL n m B + D0 n B + 6 * m + 1) (2 + σ * SL n m B + D0 n B + (6 * m + 2) + 6 * m + 1)
      (2 + σ * SL n m B + XL n - 1) (2 + σ * SL n m B + 2 * XL n - 1) (2 + σ * SL n m B + 2 * XL n)
      (fun k => 2 + σ * SL n m B + W0 n + B.outs.getD k 0) π := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC
