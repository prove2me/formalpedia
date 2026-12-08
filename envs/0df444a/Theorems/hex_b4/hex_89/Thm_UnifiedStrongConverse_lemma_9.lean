-- Prove2me | Theorems.hex_b4.hex_89.Thm_UnifiedStrongConverse_lemma_9
-- name    : UnifiedStrongConverse.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:35.242868+00:00
-- url     : https://prove2.me/theorems/b4896d7c-775e-5286-872b-4b8164a3ef4e
-- title:
--   Lemma 9 — $\mathrm{Tr}\,\rho^{AB}[\log\rho^{AB}-\log(\rho^A\otimes\rho^B)]^2\le g(|AB|)+g(|B|)$ for cq states
-- statement:
--   For every cq state $\rho^{AB}=\sum_xP_X(x)|x\rangle\langle x|_A\otimes\sigma^B_x$ ($P_X$ a probability distribution on a finite alphabet of size $|A|$, $\sigma_x$ states):
--   $$\mathrm{Tr}\,\rho^{AB}[\log\rho^{AB}-\log(\rho^A\otimes\rho^B)]^2\le g(|AB|)+g(|B|),$$
--   with $g(1)=0$, $g(2)=0.563$, $g(d)=\log^2d$ for $d\ge3$ (natural logarithm).
--
--   Differences from the source:
--   - encoding: matrix logarithms of singular states → logarithm on the support ($0$ on the kernel); reason: the cq state is supported inside $\mathrm{supp}(\rho^A\otimes\rho^B)$, so the trace only sees the support
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Lemma 9, p. 20, Eqs. (A27)-(A28)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Lemma 9** (arXiv:1205.1712v3, Lemma 9, p. 20, Eqs. (A27)-(A28)). For every cq state
`ρ^{AB} = Σ_x P_X(x)|x⟩⟨x|_A ⊗ σ_x^B` (`σ_x` states, `|A|` = size of the alphabet):
`Tr ρ^{AB}[log ρ^{AB} − log(ρ^A ⊗ ρ^B)]^2 ≤ g(|AB|) + g(|B|)`, `g(1) = 0`, `g(2) = 0.563`,
`g(d) = log² d` for `d ≥ 3` (natural logarithm). -/
theorem lemma_9 {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (P : X → ℝ) (hP : IsProbVec P) (σ : X → Matrix B B ℂ) (hσ : ∀ x, IsDensity (σ x)) :
    relEntSecond (cqState P σ) (ptrB (cqState P σ) ⊗ₖ ptrA (cqState P σ)) ≤
      gL9 (Fintype.card X * Fintype.card B) + gL9 (Fintype.card B) := by sorry

end UnifiedStrongConverse
