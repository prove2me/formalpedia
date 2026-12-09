-- Prove2me | Theorems.hex_a6.hex_12.Thm_DupuisDecoupling_Locking_lemma_6_1
-- name    : DupuisDecoupling.Locking.lemma_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:03.535479+00:00
-- url     : https://prove2.me/theorems/a612a5b6-9c68-5195-97d3-28c4c17923a1
-- title:
--   Lemma 6.1 — an $\varepsilon$-locking scheme has $I_{\rm acc}(M;C)_\omega\le\varepsilon\log N+2\eta(1-\varepsilon)+2\eta(\varepsilon)$
-- statement:
--   Let $\{\rho_m^{CK}:m\in\{1,\dots,N\}\}$ be an $\varepsilon$-locking scheme (Definition 6.2) with $0\le\varepsilon\le1$, and let $\omega^{MC}=\frac1N\sum_{i=1}^N|i\rangle\langle i|^M\otimes\rho_i^C$. Then for every measurement $\{A_x\}$ on $M$ and every measurement $\{B_y\}$ on $C$ (POVMs with finitely many outcomes), the outcome distribution $P(x,y)=\operatorname{Tr}[(A_x\otimes B_y)\omega^{MC}]$ satisfies
--   $$I(X;Y)\le\varepsilon\log N+2\eta(1-\varepsilon)+2\eta(\varepsilon),$$
--   that is, $I_{\rm acc}(M;C)_\omega\le\varepsilon\log N+2\eta(1-\varepsilon)+2\eta(\varepsilon)$, with $\eta(x)=-x\log x$, $\eta(0)=0$, $\log$ to base 2.
--
--   Differences from the source:
--   - encoding: I_acc(M; C)_ω ⩽ b, a supremum over measurements (Definition 6.1) → for all measurements {A_x} on M and {B_y} on C: I(X;Y) ⩽ b; reason: a supremum is ⩽ b iff every term is; avoids the junk value of a real sSup
--   - generalization: measurement superoperators A^{M→X}, B^{C→Y} (no quantum residue: rank-one POVM elements) → every POVM with finitely many outcomes (X any finite type); reason: the thesis's measurements are such POVMs; a general POVM is a coarse-graining of a rank-one POVM
--   - reading: ε with no stated range → 0 ⩽ ε ⩽ 1; reason: η is defined on [0, 1] (η(1 − ε) needs ε ⩽ 1); no locking scheme has ε < 0, since a trace norm is ⩾ 0
--   - encoding: messages m ∈ {1, …, N} → a finite type μ with N = |μ|; reason: relabelling; same instances
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 6.1, p. 91

import Mathlib
import Definitions.hex_c0.hex_4a.Def_DupuisDecoupling_Locking_Basic

open Matrix
open scoped ComplexOrder Kronecker

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Lemma 6.1** (p. 91). Let `{ρ_m^{CK} : m ∈ {1,…,N}}` be an `ε`-locking scheme
(Definition 6.2) and `ω^{MC} = (1/N) Σ_i |i⟩⟨i|^M ⊗ ρ_i^C`. Then
`I_acc(M; C)_ω ⩽ ε log N + 2η(1 − ε) + 2η(ε)`, `η(x) = −x log x`, `log` to base 2.
`I_acc(M; C)_ω ⩽ b` is stated as: for all measurements `{A_x}` on `M` and `{B_y}` on `C` (POVMs with
finitely many outcomes), the outcome mutual information is at most `b`. The message register is
the finite type `μ` with `N = |μ|`; `0 ⩽ ε ⩽ 1` is the domain of `η(1 − ε)`. -/
theorem lemma_6_1 {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [Fintype K] [DecidableEq K] (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ρ : μ → Matrix (C × K) (C × K) ℂ) (hlock : IsLockingScheme ε ρ)
    (X Y : Type) [Fintype X] [Fintype Y] (EM : X → Matrix μ μ ℂ) (EC : Y → Matrix C C ℂ)
    (hEM : IsPOVM EM) (hEC : IsPOVM EC) :
    mutualInfo (measJoint EM EC (omegaMC ρ)) ≤
      ε * Real.logb 2 (Fintype.card μ) + 2 * eta (1 - ε) + 2 * eta ε := by sorry

end DupuisDecoupling.Locking
