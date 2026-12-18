-- Prove2me | Theorems.hex_be.hex_d2.Thm_WernerNondistill_theorem_3_1
-- name    : WernerNondistill.theorem_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:47:32.421483+00:00
-- url     : https://prove2.me/theorems/bed21e46-9bcb-5b41-8341-e0e5313b4e0c
-- title:
--   Theorem 3.1 — map formulation: $k$-copy undistillable $\iff\Phi_{\alpha,d}^{\otimes k}$ 2-positive $\iff q_k(\alpha,C)\ge0$ on rank $\le2$
-- statement:
--   Fix $d\ge2$. For every $k\ge1$ and $\alpha\in[-1,1]$ the following are equivalent: (1) $\rho_\alpha^{(d)}$ is $k$-copy undistillable; (2) $\Phi_{\alpha,d}^{\otimes k}$ is 2-positive; (3) $q_k(\alpha,C)\ge0$ for every $C\in L((\mathbb C^d)^{\otimes k})$ with $\mathrm{rank}C\le2$. In particular, the unrestricted endpoint conjecture (4) — $q_k(-\frac12,C)\ge0$ for every $k\ge1$ and every $C$ of rank at most two — holds if and only if every tensor power $\Phi_d^{\otimes k}$ ($k\ge1$) of $\Phi_d=\Phi_{-1/2,d}$, $\Phi_d(X)=\mathrm{Tr}(X)I_d-\frac12X$, is 2-positive.
--
--   Differences from the source:
--   - reading: the unrestricted endpoint conjecture → Eq. (4) for the fixed d: q_k(−1/2, C) ≥ 0 for every k ≥ 1 and every C of rank at most two on (ℂ^d)^{⊗k}; reason: Eq. (4), p. 2, is the conjecture the sentence refers to; d is fixed in the theorem
--   - encoding: Φ is 2-positive → EquivPosMaps.TwoPositive.KPositive 2 Φ: id_{M_2} ⊗ Φ maps every PSD matrix to a PSD matrix; reason: the standard notion used in the proof
--   - encoding: Φ^{⊗k}_{α,d} → the linear map determined on product matrix units by ⊗_i Φ(E_{a_i b_i}); reason: the tensor power of linear maps in the fixed basis
--   - encoding: k-copy distillability: (ρ^Γ)^{⊗k} has a negative expectation on a vector of Schmidt rank at most two → the published WernerTwoCopy.NCopyDistillable (Schmidt rank = rank of the regrouped coefficient matrix, real part of the expectation < 0); reason: the paper's working criterion of Sec. 1; same notion
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Theorem 3.1, p. 5

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
import Definitions.hex_87.hex_29.Def_WernerNondistill_MapForm
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill
import Definitions.hex_b6.hex_6a.Def_EquivPosMaps_TwoPositive_Basic

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Theorem 3.1, p. 5: "(Map formulation). For fixed integers `d ≥ 2` and `k ≥ 1`, and for
`α ∈ [−1, 1]`, the following are equivalent: (1) `ρ_α` is k-copy undistillable; (2) `Φ^{⊗k}_{α,d}` is
2-positive; (3) `q_k(α, C) ≥ 0` for every `C ∈ L((ℂ^d)^{⊗k})` with `rank C ≤ 2`. In particular, the
unrestricted endpoint conjecture is equivalent to 2-positivity of every tensor power of
`Φ_d := Φ_{−1/2,d}`, `Φ_d(X) = Tr(X) I_d − ½X` (21)."

The unrestricted endpoint conjecture is Eq. (4), p. 2: `q_k(−1/2, C) ≥ 0` for every `k ≥ 1` and
every `C` of rank at most two (for the fixed `d`). 2-positive is the published
`EquivPosMaps.TwoPositive.KPositive 2` (`id_{M_2} ⊗ Φ` maps PSD matrices to PSD matrices).
-/

open Matrix
open WernerTwoCopy EquivPosMaps.TwoPositive

namespace WernerNondistill

/-- **Theorem 3.1** (map formulation). Fix `d ≥ 2`. For every `k ≥ 1` and `α ∈ [−1, 1]`:
`ρ_α` is not `k`-copy distillable ⟺ `Φ_{α,d}^{⊗k}` is 2-positive ⟺ `q_k(α, C) ≥ 0` for every
`C ∈ L((ℂ^d)^{⊗k})` of rank at most two. In particular, endpoint nonnegativity (4) for all `k ≥ 1`
holds iff every tensor power of `Φ_d = Φ_{−1/2,d}` is 2-positive. -/
theorem theorem_3_1 (d : ℕ) (hd : 2 ≤ d) :
    (∀ k : ℕ, 1 ≤ k → ∀ α : ℝ, -1 ≤ α → α ≤ 1 →
      (¬ NCopyDistillable (werner d α) k ↔ KPositive 2 (tensorPowMap (phiMap α d) k)) ∧
      (KPositive 2 (tensorPowMap (phiMap α d) k) ↔
        ∀ C : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ, C.rank ≤ 2 → 0 ≤ qForm α C)) ∧
    ((∀ k : ℕ, 1 ≤ k → ∀ C : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ, C.rank ≤ 2 →
        0 ≤ qForm (-1 / 2) C) ↔
      ∀ k : ℕ, 1 ≤ k → KPositive 2 (tensorPowMap (phiMap (-1 / 2) d) k)) := by sorry

end WernerNondistill
