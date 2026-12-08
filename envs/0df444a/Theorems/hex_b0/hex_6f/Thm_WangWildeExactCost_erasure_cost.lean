-- Prove2me | Theorems.hex_b0.hex_6f.Thm_WangWildeExactCost_erasure_cost
-- name    : WangWildeExactCost.erasure_cost
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:47.698806+00:00
-- url     : https://prove2.me/theorems/b06f0cb1-5274-5779-a228-3ef831b529f8
-- title:
--   Eqs. (227)-(229) — $E_{\rm PPT}(\mathcal E_p)=E_{\rm PPT}(J^{\mathcal E_p}/d)=E_N(J^{\mathcal E_p}/d)=\log_2(d[1-p]+p)$
-- statement:
--   For the erasure channel $\mathcal E_p(\rho)=(1-p)\rho+p|e\rangle\langle e|$ on a $d$-dimensional input ($d\ge1$, output dimension $d+1$) and $p\in[0,1]$,
--   $$E_{\rm PPT}(\mathcal E_p)=E_{\rm PPT}(J^{\mathcal E_p}/d)=E_N(J^{\mathcal E_p}/d)=\log_2(d[1-p]+p).$$
--
--   Differences from the source:
--   - encoding: (1−p)ρ + p|e⟩⟨e| on states → (1−p)X + p Tr[X] |e⟩⟨e| on all operators, output basis Option (Fin d) with none = |e⟩; reason: the linear extension; identical on states
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: (n, M) sequential code with the last channel's memories A_nB_n trivial and exactness (156)-(160) / (162) → SeqCode with arbitrary final memories traced out; exactness IsExactSeq in the matrix-element form (156)-(160); reason: the paper notes the final memories can be taken trivial without loss of generality (p. 15): appending a partial trace (completely-PPT-preserving) maps one form to the other with the same M; (156) is the paper's definition and (162) is its stated equivalent
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Eqs. (227)-(229), p. 21

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs
import Definitions.hex_68.hex_f3.Def_WangWildeExactCost_Channels

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Eqs. (227)-(229)** (arXiv:1809.09592v2, p. 21). For the erasure channel `E_p` on `ℂ^d`,
`p ∈ [0,1]`: `E_PPT(E_p) = E_PPT(J^{E_p}/d) = E_N(J^{E_p}/d) = log₂(d[1−p] + p)`. -/
theorem erasure_cost (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    seqCost (erasure d p) = stateCost (((d : ℂ))⁻¹ • choi (erasure d p)) ∧
    stateCost (((d : ℂ))⁻¹ • choi (erasure d p)) = logNeg (((d : ℂ))⁻¹ • choi (erasure d p)) ∧
    logNeg (((d : ℂ))⁻¹ • choi (erasure d p)) =
      ((Real.logb 2 ((d : ℝ) * (1 - p) + p) : ℝ) : EReal) := by sorry

end WangWildeExactCost
