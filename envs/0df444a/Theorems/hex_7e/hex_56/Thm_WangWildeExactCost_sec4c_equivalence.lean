-- Prove2me | Theorems.hex_7e.hex_56.Thm_WangWildeExactCost_sec4c_equivalence
-- name    : WangWildeExactCost.sec4c_equivalence
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:21.977515+00:00
-- url     : https://prove2.me/theorems/7e56be35-1879-5c54-ad6c-3e5faf634dcc
-- title:
--   Sec. IV.C — a sequential code is exact iff no adaptive discrimination strategy distinguishes it: (162) ⇔ (171)
-- statement:
--   Let $N_{A\to B}$ be a quantum channel, $n\ge1$ and $C$ an $(n,M)$ sequential simulation code (Eq. (155)). Then $C$ satisfies the exact simulation condition (156) (equivalently (162)) if and only if, for every adaptive discrimination strategy $\{\rho,\mathcal A,Q\}$ — an initial state $\rho_{R_1A_1}$, channels $\mathcal A^{(i)}_{R_iB_i\to R_{i+1}A_{i+1}}$ ($i<n$, separable references) and a measurement $\{Q_{R_nB_n},1-Q_{R_nB_n}\}$ —
--   $$\operatorname{Tr}Q_{R_nB_n}\rho_{R_nB_n}=\operatorname{Tr}Q_{R_nB_n}\tau_{R_nB_n},\qquad(171)$$
--   with $\rho_{R_nB_n}$ the final state for the actual channel uses (167)-(168) and $\tau_{R_nB_n}$ the final state for the simulation (169)-(170).
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: (n, M) sequential code with the last channel's memories A_nB_n trivial and exactness (156)-(160) / (162) → SeqCode with arbitrary final memories traced out; exactness IsExactSeq in the matrix-element form (156)-(160); reason: the paper notes the final memories can be taken trivial without loss of generality (p. 15): appending a partial trace (completely-PPT-preserving) maps one form to the other with the same M; (156) is the paper's definition and (162) is its stated equivalent
--   - encoding: the separable reference systems R_i and the trace Tr Qρ → countable index types R s; the trace pairing Σ_p Σ_q Q_{pq} ρ_{qp}; reason: same instances; Q is bounded and ρ trace class
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Sec. IV.C, equivalence of (171) and (162), p. 17

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Sec. IV.C, equivalence of (171) and (162)** (arXiv:1809.09592v2, pp. 16-18). For every channel
`N_{A→B}`, `n ≥ 1` and `(n, M)` sequential code, the code is an exact simulation (Eqs. (156)-(160),
equivalently (162)) iff `Tr Q ρ_{R_nB_n} = Tr Q τ_{R_nB_n}` (Eq. (171)) for every adaptive
discrimination strategy `{ρ, A, Q}` (Eqs. (167)-(170)). -/
theorem sec4c_equivalence {A B : Type} [Countable A] [Countable B] (N : Op A → Op B) (hN : IsTraceClassChannel N)
    (n : ℕ) (hn : 1 ≤ n) (C : SeqCode A B n) :
    IsExactSeq N C ↔
      ∀ S : AdaptiveStrategy A B n, traceProd S.Q (S.realOut N) = traceProd S.Q (S.simOut C) := by sorry

end WangWildeExactCost
