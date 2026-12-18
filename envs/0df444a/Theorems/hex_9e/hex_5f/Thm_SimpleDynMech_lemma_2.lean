-- Prove2me | Theorems.hex_9e.hex_5f.Thm_SimpleDynMech_lemma_2
-- name    : SimpleDynMech.lemma_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:53.346632+00:00
-- url     : https://prove2.me/theorems/9e5f880f-8b21-58f4-ab46-3a82e0735b57
-- title:
--   Lemma 2 — envelope formula U_t(v) = ∫_0^v Σ_j δ_j r_j(u) Π_{t≤i<j}(1 − r_i(u)) du
-- statement:
--   Let $M=(r_t,p_t)_{t\in[T]}$ be an anonymous, incentive-compatible mechanism (satisfying voluntary participation $p_t(0)=0$, the paper's standing convention) in a multi-period market. Then for every $t\in[T]$ and $v\in[0,1]$,
--   $$U_t(v)=\int_0^v\sum_{j=t}^{T}\delta_j\,r_j(u)\prod_{t\le i<j}(1-r_i(u))\,du .$$
--
--   Differences from the source:
--   - encoding: periods t ∈ {1,…,T}, U_{T+1} ≡ 0 → periods t ∈ {0,…,T−1} (ℕ, t < T), utility M T ≡ 0; reason: Lean index base; a shift by one, same instances
--   - reading: an anonymous and incentive-compatible mechanism → hypotheses IsIC M and IsVP M (p_t(0) = 0); reason: the paper assumes voluntary participation of every mechanism it speaks about (p. 10), and the proof uses it to get U_t(0) = 0 (p. 13)
-- source:
--   Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms, arXiv:2410.11738v1, Lemma 2, p. 13

import Mathlib
import Definitions.hex_10.hex_5a.Def_SimpleDynMech_Mechanism

namespace SimpleDynMech

open MeasureTheory Set

/-- **Lemma 2** (Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms,
arXiv:2410.11738v1, Lemma 2, p. 13). For an anonymous and incentive-compatible mechanism `M` with
allocation functions `r_1, …, r_T`,
`U_t(v) = ∫_0^v Σ_{j=t}^T δ_j r_j(u) Π_{t ≤ i < j} (1 − r_i(u)) du`.

**Formalization Note.**
* Periods are `t = 0, …, T-1`; the sum runs over `j ∈ [t, T)` and the product over `i ∈ [t, j)`.
* `M` satisfies (VP) (`p_t(0) = 0`): the paper assumes voluntary participation for every
  mechanism it speaks about (p. 10), and the proof uses it to get `U_t(0) = 0` (p. 13).
* The formula is claimed for every `t ∈ [T]` and every `v ∈ [0,1]`; `du` is Lebesgue measure
  (an interval integral). No measurability of `r` is assumed: the integrand agrees a.e. with
  `d/du U_t` (Lemma 1), so it is integrable. -/
theorem lemma_2 (m : Market) (M : Mechanism m) (hIC : IsIC M) (hVP : IsVP M) :
    ∀ t < m.T, ∀ v ∈ Icc (0 : ℝ) 1,
      utility M t v = ∫ u in (0 : ℝ)..v,
        ∑ j ∈ Finset.Ico t m.T, m.δ j * M.r j u * ∏ i ∈ Finset.Ico t j, (1 - M.r i u) := by sorry

end SimpleDynMech
