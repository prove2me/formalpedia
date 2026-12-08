-- Prove2me | Theorems.hex_a8.hex_a9.Thm_WangWildeExactCost_depolarizing_cost
-- name    : WangWildeExactCost.depolarizing_cost
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:47.595715+00:00
-- url     : https://prove2.me/theorems/a8a94811-2b2e-5765-a761-f87c573cc8a4
-- title:
--   Eq. (232) — $E_{\rm PPT}(N_{D,p})=\log_2d(1-p)$ if $1-p\ge1/d$, else $0$
-- statement:
--   For the qudit depolarizing channel $N_{D,p}(\rho)=(1-p)\rho+\frac p{d^2-1}\sum_{(i,j)\ne(0,0)}X^iZ^j\rho(X^iZ^j)^\dagger$ with $d\ge2$ and $p\in[0,1]$,
--   $$E_{\rm PPT}(N_{D,p})=\begin{cases}\log_2d(1-p)&\text{if }1-p\ge\frac1d,\\0&\text{if }1-p<\frac1d.\end{cases}$$
--
--   Differences from the source:
--   - encoding: d-dimensional generalized Paulis X, Z → pauliX d (|k⟩ ↦ |k+1 mod d⟩) and pauliZ d (|k⟩ ↦ e^{2πik/d}|k⟩) on Fin d; reason: the standard generalized Pauli operators; d ≥ 2 as in the isotropic-state formula (29)
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: (n, M) sequential code with the last channel's memories A_nB_n trivial and exactness (156)-(160) / (162) → SeqCode with arbitrary final memories traced out; exactness IsExactSeq in the matrix-element form (156)-(160); reason: the paper notes the final memories can be taken trivial without loss of generality (p. 15): appending a partial trace (completely-PPT-preserving) maps one form to the other with the same M; (156) is the paper's definition and (162) is its stated equivalent
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Eq. (232), p. 21

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs
import Definitions.hex_68.hex_f3.Def_WangWildeExactCost_Channels

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Eq. (232)** (arXiv:1809.09592v2, p. 21). For the qudit depolarizing channel `N_{D,p}`, `d ≥ 2`,
`p ∈ [0,1]`: `E_PPT(N_{D,p}) = log₂ d(1−p)` if `1 − p ≥ 1/d` and `0` if `1 − p < 1/d`. -/
theorem depolarizing_cost (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    seqCost (depolarizing d p) =
      if 1 / (d : ℝ) ≤ 1 - p then ((Real.logb 2 ((d : ℝ) * (1 - p)) : ℝ) : EReal) else 0 := by sorry

end WangWildeExactCost
