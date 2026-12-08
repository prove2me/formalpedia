-- Prove2me | Theorems.hex_ad.hex_fa.Thm_UnifiedStrongConverse_lemma_8
-- name    : UnifiedStrongConverse.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:32.801479+00:00
-- url     : https://prove2.me/theorems/adfa83f6-6b4e-5b5f-8b54-0db1a9d72625
-- title:
--   Lemma 8 — above $\max I(A\rangle B)$, $-sR+\min_\rho E_0(s,N)_\rho>0$ for $s$ near $0^-$
-- statement:
--   Let $N:A'\to B$ be a channel and $A$ a finite reference. If $R>\max_{\rho^{AA'}}I(A\rangle B)_\sigma$, $\sigma^{AB}=(\mathrm{id}_A\otimes N)(\rho^{AA'})$, then there is $t\in[-1/2,0)$ such that for every $s\in(t,0)$, $-sR+\min_{\rho^{AA'}}E_0(s,N)_\rho>0$. The maximum and the minimum are over the compact set of states on $AA'$ and are attained: the hypothesis says $I(A\rangle B)_\sigma<R$ for every state, and the conclusion gives, for each such $s$, a $c>0$ with $-sR+E_0(s,N)_\rho\ge c$ for every state $\rho^{AA'}$.
--
--   Differences from the source:
--   - encoding: $R>\max_\rho I(A\rangle B)$ and $\min_\rho E_0>\dots$ → $\forall\rho,\ I(A\rangle B)<R$ and $\exists c>0\ \forall\rho,\ -sR+E_0\ge c$; reason: both functions are continuous on the compact set of states, so max and min are attained and the forms are equivalent; avoids real sup/inf junk values
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Lemma 8, p. 20, Eq. (A22)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Lemma 8** (arXiv:1205.1712v3, Lemma 8, p. 20, Eq. (A22)). For a channel `N : A' → B` and a
finite reference `A`: if `R > max_{ρ^{AA'}} I(A⟩B)_σ` (`σ^{AB} = (id_A ⊗ N)(ρ^{AA'})`), then there
is `t ∈ [−1/2, 0)` such that for every `s ∈ (t, 0)`, `−sR + min_{ρ^{AA'}} E_0(s, N)_ρ > 0`
(the maximum and the minimum over the compact set of states are attained). -/
theorem lemma_8 {A A' B : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] (N : MatrixMap A' B ℂ) (hN : IsCPTP N) (R : ℝ)
    (hR : ∀ ρ : Matrix (A × A') (A × A') ℂ, IsDensity ρ → coherentInfo (idTensor A N ρ) < R) :
    ∃ t ∈ Set.Ico (-1 / 2 : ℝ) 0, ∀ s ∈ Set.Ioo t 0, ∃ c : ℝ, 0 < c ∧
      ∀ ρ : Matrix (A × A') (A × A') ℂ, IsDensity ρ → c ≤ -s * R + E0q s N ρ := by sorry

end UnifiedStrongConverse
