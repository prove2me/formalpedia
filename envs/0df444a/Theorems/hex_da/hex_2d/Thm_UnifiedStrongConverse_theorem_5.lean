-- Prove2me | Theorems.hex_da.hex_2d.Thm_UnifiedStrongConverse_theorem_5
-- name    : UnifiedStrongConverse.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:35.406368+00:00
-- url     : https://prove2.me/theorems/da2db1cf-f97d-5a41-a5d4-e4106c36cadb
-- title:
--   Theorem 5 — $g(0)=0$, $g'(0)=I(A\rangle B)_\sigma$, and $g(s)+(s+1)\log|A|$ is increasing
-- statement:
--   For every state $\sigma^{AB}$, the function $g(s)=-\log\mathrm{Tr}[\mathrm{Tr}_A(\sigma^{AB})^{1/(1+s)}]^{s+1}$ (84), taken for every $s>-1$, satisfies $g(0)=0$ (85), has derivative $g'(0)=I(A\rangle B)_\sigma$ at $0$ (86), and $g(s)+(s+1)\log|A|$ is (non-strictly) increasing on $[-1/2,0]$.
--
--   Differences from the source:
--   - reading: $g$ defined by (84) for $s\in[-1/2,0)$ → the formula (84) for every $s>-1$; reason: the printed domain omits $0$, where (85) and (86) evaluate $g$; the formula is meaningful for $s>-1$
--   - generalization: derivative at $s=0$ and monotonicity in $s$ on $[-1/2,0)$ → two-sided derivative (`HasDerivAt`) at $0$ and monotonicity on the closed interval $[-1/2,0]$; reason: a two-sided derivative gives the one-sided one; monotonicity on $[-1/2,0]$ restricts to $[-1/2,0)$
--   - reading: "increasing" → non-strictly increasing (`MonotoneOn`); reason: for $|A|=1$, $g\equiv0$ and $g(s)+(s+1)\cdot0$ is constant, so strict monotonicity is false
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Theorem 5, p. 12, Eqs. (84)-(86)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Theorem 5** (arXiv:1205.1712v3, Theorem 5, p. 12, Eqs. (84)-(86)). For every state `σ^{AB}`,
the function `g(s) = −log Tr[Tr_A (σ^{AB})^{1/(1+s)}]^{s+1}` (formula (84), for `s > −1`) satisfies
`g(0) = 0` (85), `g'(0) = I(A⟩B)_σ` (86, two-sided derivative), and `g(s) + (s+1) log|A|` is
(non-strictly) increasing on `[−1/2, 0]`. -/
theorem theorem_5 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (σ : Matrix (A × B) (A × B) ℂ) (hσ : IsDensity σ) :
    gExp σ 0 = 0 ∧ HasDerivAt (gExp σ) (coherentInfo σ) 0 ∧
      MonotoneOn (fun s : ℝ => gExp σ s + (s + 1) * Real.log (Fintype.card A))
        (Set.Icc (-1 / 2 : ℝ) 0) := by sorry

end UnifiedStrongConverse
