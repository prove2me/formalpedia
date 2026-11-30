-- Prove2me | Theorems.hex_a9.hex_d8.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_wire_hyp
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.LC.wire_hyp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:20.308563+00:00
-- url     : https://prove2.me/theorems/a9d8edf5-d6be-4fd4-94e3-e076e0252da9
-- title:
--   Input-wire gates of a slot of the robust mesa circuit
-- statement:
--   Throughout, $C=$ `tlBuild n m Γ B` is the robust truncated-linear mesa circuit of the definition file `NetworkEquilibriumCLS_LinearNash_FGHS25TL`. For a perturbation $\pi:\mathbb N\to\mathbb R$ and input $y\in\mathbb R^2$, $V_v=$ `tv C π y v` is the value of variable $v$ when gate $k$ (variable $k+2$) is evaluated as $T_{[0,1]}(\alpha x_l+\beta x_r+\gamma+\pi_k)$, with $T_{[0,1]}(t)=\max(0,\min(1,t))$ written `clip`. The circuit has four slots $\sigma\in\{0,1,2,3\}$ of length $SL$, slot $\sigma$ starting at variable $2+\sigma\,SL$; $B$ is a well-formed Boolean circuit with $w=B.n\ge1$ input wires and $n\ge1$.
--
--   **Statement (input-wire gates).** For every slot $\sigma<4$, input $y$ and wire $w<B.n$, the variable $2+\sigma SL+W_0+w$ is computed by the gate `wireGate n (σ % 2) (σ / 2) (2 + σ SL) w`. That is, if this gate is $(l,r,\alpha,\beta,\gamma)$ then
--   $$V_{2+\sigma SL+W_0+w}=T_{[0,1]}\big(\alpha V_l+\beta V_r+\gamma+\pi_{\sigma SL+W_0+w}\big).$$
--   These gates feed the decoded digits of both coordinates and the two parity bits of $\sigma$ into the simulated Boolean circuit. The lemma identifies the gate at that position of `tlBuild`.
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

theorem wire_hyp (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (σ : ℕ) (hσ : σ < 4) (y : Fin 2 → ℝ) (w : ℕ) (hw : w < B.n) :
    tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + W0 n + w) =
      clip ((wireGate n (σ % 2) (σ / 2) (2 + σ * SL n m B) w).a *
          tv (tlBuild n m Γ B) π y (wireGate n (σ % 2) (σ / 2) (2 + σ * SL n m B) w).l +
        (wireGate n (σ % 2) (σ / 2) (2 + σ * SL n m B) w).b *
          tv (tlBuild n m Γ B) π y (wireGate n (σ % 2) (σ / 2) (2 + σ * SL n m B) w).r +
        (wireGate n (σ % 2) (σ / 2) (2 + σ * SL n m B) w).c + π (σ * SL n m B + W0 n + w)) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC
