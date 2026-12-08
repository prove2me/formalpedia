-- Prove2me | Theorems.hex_77.hex_16.Thm_UnifiedStrongConverse_theorem_4
-- name    : UnifiedStrongConverse.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:00.816475+00:00
-- url     : https://prove2.me/theorems/7716b23f-1abe-55ee-b7aa-b15f7605d732
-- title:
--   Theorem 4 — unified quantum converse $d^{(q)}(F\|e^{-nR})\le K^{(q)}(A;B^n)_\rho$
-- statement:
--   Let $D$ be a generalized divergence with Property 1 (data processing) and the monotonicity part of Property 3 for $d^{(q)}$. Let $N:A'\to B$ be a channel and $n\ge1$. For every $(n,R,1-F)$ code with $|S|=|A|=M=e^{nR}$ messages ($\phi^{AS}$ maximally entangled, CPTP encoder $E^{S\to A'^n}$ and decoder $T^{B^n\to\hat S}$, fidelity at least $F$) and $F\ge e^{-nR}$:
--   $$d^{(q)}(F\|e^{-nR})\le K^{(q)}(A;B^n)_\rho,\qquad\rho^{AB^n}=(\mathrm{id}_A\otimes N^{\otimes n}\circ E)(\phi^{AS}).\qquad(73)$$
--
--   Differences from the source:
--   - reading: $e^{nR}$ messages, rate $R$ → $M\ge1$ messages (an integer), $R=\log M/n$, $e^{-nR}$ written $1/M$; reason: the message set $\{1,\dots,e^{nR}\}$ (p. 6) and $R=\log|S|/n$ (66) have an integer size
--   - reading: $\phi^{AS}$ with $S$ maximally mixed → $|A|=|S|=M$ and $\phi^{AS}$ maximally entangled; reason: (75) needs $\mathrm{Tr}(1_A\otimes\sigma^{\hat S})=e^{nR}$, i.e. $|A|=|S|$
--   - generalization: the standing $D$ with Properties 1-3 → Property 1 and the monotonicity half of Property 3 for $d^{(q)}$ (non-strict), without Property 2, the $d^{(c)}$ part or basis independence; reason: the proof (76)-(80) uses only data processing and the monotonicity of $d^{(q)}$ in the standard basis of the two-dimensional $C$; every $D$ with all properties satisfies these
--   - encoding: real-valued divergence $D$ and infima $K$ → values in `EReal` ($[-\infty,+\infty]$); reason: Rényi divergences and the infima can be $\pm\infty$; Lean convention, same instances
--   - encoding: $n\in\mathbb N$ channel uses, a nonempty message set → hypotheses $1\le n$, $1\le M$; reason: nondegeneracy conditions; the paper counts channel uses from 1 and messages from 1
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Theorem 4, p. 11, Eq. (73)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Theorem 4** (arXiv:1205.1712v3, Theorem 4, p. 11, Eq. (73)). Let `D` be a generalized
divergence with Property 1 (data processing) and the monotonicity half of Property 3 for `d^(q)`.
For every channel `N : A' → B`, every `n ≥ 1` and every `(n, R, 1 − F)` code with `M = e^{nR}`
messages (`|A| = |S| = M`, `φ^{AS}` maximally entangled, so `e^{−nR} = 1/M`) and `F ≥ e^{−nR}`:
`d^(q)(F‖e^{−nR}) ≤ K^(q)(A;B^n)_ρ`, `ρ^{AB^n} = (id_A ⊗ N^{⊗n} ∘ E)(φ^{AS})`. -/
theorem theorem_4 (D : GenDiv) (hD1 : Prop1 D) (hD3 : Prop3qMono D)
    {a' b : Type} [Fintype a'] [DecidableEq a'] [Fintype b] [DecidableEq b]
    (N : MatrixMap a' b ℂ) (hN : IsCPTP N) (n M : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (C : QCode M (Fin n → a') (Fin n → b)) (F : ℝ)
    (hF1 : 1 / (M : ℝ) ≤ F) (hF : F ≤ C.fidelity (tensorPow N n)) :
    dq D F (1 / (M : ℝ)) ≤ Kq D (C.output (tensorPow N n)) := by sorry

end UnifiedStrongConverse
