-- Prove2me | Theorems.hex_63.hex_61.Thm_UnifiedStrongConverse_theorem_1
-- name    : UnifiedStrongConverse.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:05.859356+00:00
-- url     : https://prove2.me/theorems/636132c9-c9a5-5b72-acec-58fb1f30b6fb
-- title:
--   Theorem 1 — unified classical converse $d^{(c)}(1-\varepsilon\|e^{-nR})\le K^{(c)}(M;B^n)_\rho$
-- statement:
--   Let $D$ be a generalized divergence with Properties 1, 2 and the monotonicity part of Property 3 for $d^{(c)}$. Let $N:A'\to B$ be a channel and $n\ge1$. For every $(n,R,\varepsilon)$ code for classical information with $M=e^{nR}$ messages (randomized encoder and decoder, arbitrary, possibly entangled, signal states on $A'^n$, a POVM on $B^n$) and $\varepsilon\le1-e^{-nR}$:
--   $$d^{(c)}(1-\varepsilon\|e^{-nR})\le K^{(c)}(M;B^n)_\rho,\qquad\rho^{MB^n}=\sum_xP_X(x)|x\rangle\langle x|\otimes N^{\otimes n}(\rho_x).\qquad(40)$$
--
--   Differences from the source:
--   - reading: $e^{nR}$ messages, rate $R$ → $M\ge1$ messages (an integer), $R=\log M/n$, $e^{-nR}$ written $1/M$; reason: the message set $\{1,\dots,e^{nR}\}$ (p. 6) and $R=\log|S|/n$ (66) have an integer size
--   - generalization: the standing $D$ with Properties 1-3 → Properties 1, 2 and the monotonicity half of Property 3 for $d^{(c)}$ (non-strict), without the $d^{(q)}$ part or basis independence; reason: the proof (41)-(44) uses Lemma 3 (Properties 1, 2), Lemma 2 (data processing) and the monotonicity of $d^{(c)}$ in the standard basis; every $D$ with all properties satisfies these
--   - encoding: "possibly randomized" encoder and decoder → stochastic matrices $P_{X|S}$, $P_{\hat S|Y}$; reason: the paper models them as conditional distributions (p. 6)
--   - encoding: real-valued divergence $D$ and infima $K$ → values in `EReal` ($[-\infty,+\infty]$); reason: Rényi divergences and the infima can be $\pm\infty$; Lean convention, same instances
--   - encoding: $n\in\mathbb N$ channel uses, a nonempty message set → hypotheses $1\le n$, $1\le M$; reason: nondegeneracy conditions; the paper counts channel uses from 1 and messages from 1
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Theorem 1, p. 7, Eq. (40)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Theorem 1** (arXiv:1205.1712v3, Theorem 1, p. 7, Eq. (40)). Let `D` be a generalized
divergence with Properties 1, 2 and the monotonicity half of Property 3 for `d^(c)`. For every
channel `N : A' → B`, every `n ≥ 1` and every `(n, R, ε)` code for classical information with
`M = e^{nR}` messages (signal states on `A'^n` may be entangled across the uses) and
`ε ≤ 1 − e^{−nR}`: `d^(c)(1 − ε‖e^{−nR}) ≤ K^(c)(M;B^n)_ρ`, `ρ^{MB^n} = Σ_x P_X(x)|x⟩⟨x| ⊗ N^{⊗n}(ρ_x)`. -/
theorem theorem_1 (D : GenDiv) (hD1 : Prop1 D) (hD2 : Prop2 D) (hD3 : Prop3cMono D)
    {a' b X Y : Type} [Fintype a'] [DecidableEq a'] [Fintype b] [DecidableEq b]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (N : MatrixMap a' b ℂ) (hN : IsCPTP N) (n M : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (C : CQCode M X Y (Fin n → a') (Fin n → b)) (ε : ℝ)
    (hε : C.errorProb (tensorPow N n) ≤ ε) (hε1 : ε ≤ 1 - 1 / (M : ℝ)) :
    dc D (1 - ε) (1 / (M : ℝ)) ≤ Kc D (C.cqOut (tensorPow N n)) := by sorry

end UnifiedStrongConverse
