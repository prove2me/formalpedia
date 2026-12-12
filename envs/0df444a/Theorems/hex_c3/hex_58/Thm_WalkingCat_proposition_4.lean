-- Prove2me | Theorems.hex_c3.hex_58.Thm_WalkingCat_proposition_4
-- name    : WalkingCat.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:29.814848+00:00
-- url     : https://prove2.me/theorems/c358b756-064b-571e-be52-f76110271d53
-- title:
--   Proposition 4 — synchronization overhead from local reloading: $T_{\mathrm{SEC}}^{(N_{\mathrm{blk}})}\le T_{\mathrm{SEC}}^{(0)}+\frac{3}{20}N_{\mathrm{blk}}m_{\mathrm{reload}}$
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space and let $N_{\mathrm{blk}}\ge1$ memory blocks run one syndrome-extraction cycle (SEC). For each block $i$:
--
--   1. $M_i:\Omega\to\mathbb N$ is the number of loss-triggered reload rounds executed by block $i$, an integrable random variable, with the same mean $m_{\mathrm{reload}}=\mathbb E[M_i]$ for every $i$;
--   2. $C_i:\Omega\to\mathbb R$ is the completion time of block $i$, a measurable nonnegative random variable; each local reload adds at most $\Delta T_{\mathrm{reload}}=3/20$ POC to the nominal SEC time $T_{\mathrm{SEC}}^{(0)}$, that is $C_i\le T_{\mathrm{SEC}}^{(0)}+\tfrac{3}{20}M_i$.
--
--   Then the synchronized SEC time $T_{\mathrm{SEC}}^{(N_{\mathrm{blk}})}=\mathbb E[\max_i C_i]$ satisfies
--   $$T_{\mathrm{SEC}}^{(N_{\mathrm{blk}})}\le T_{\mathrm{SEC}}^{(0)}+\frac{3}{20}N_{\mathrm{blk}}\,m_{\mathrm{reload}},\tag{9}$$
--   and, if $T_{\mathrm{SEC}}^{(0)}>0$, the relative overhead obeys
--   $$\frac{T_{\mathrm{SEC}}^{(N_{\mathrm{blk}})}-T_{\mathrm{SEC}}^{(0)}}{T_{\mathrm{SEC}}^{(0)}}\le\frac{3N_{\mathrm{blk}}\,m_{\mathrm{reload}}}{20\,T_{\mathrm{SEC}}^{(0)}} .$$
--
--   With the paper's reload probabilities this caps the slowdown of a 100-block synchronized memory below $0.04\%$.
--
--   Differences from the source:
--   - reading: "their average SEC time $T_{\mathrm{SEC}}^{(N_{\mathrm{blk}})}$" → $\mathbb E[\max_i C_i]$ with $C_i\le T_{\mathrm{SEC}}^{(0)}+\frac{3}{20}M_i$ the completion time of block $i$; reason: the proof (p. 33) bounds each block's completion time by $T_{\mathrm{SEC}}^{(0)}+M_i\Delta T_{\mathrm{reload}}$ and says synchronization forces every block to wait for the slowest one.
--   - encoding: $N_{\mathrm{blk}}$ blocks → $N_{\mathrm{blk}}\ge1$; reason: a maximum over no blocks is undefined.
--   - encoding: $m_{\mathrm{reload}}=\mathbb E[M_i]$ → $M_i$ integrable and $m_{\mathrm{reload}}$ a real number; reason: the paper's $m_{\mathrm{reload}}$ is a finite number; an infinite mean makes the bound empty.
--   - encoding: completion times → measurable random variables with $C_i\ge0$; reason: they are durations, and this makes $\mathbb E[\max_iC_i]$ well defined.
--   - encoding: the relative form divides by $T_{\mathrm{SEC}}^{(0)}$ → stated under $T_{\mathrm{SEC}}^{(0)}>0$; reason: a nominal SEC time is a positive duration (33.70, 27.70, 28.15 POC in the paper), and the quotient is undefined at $0$.
--   - generalization: $T_{\mathrm{SEC}}^{(0)}$ a nominal SEC time (a positive duration) → Eq. (9) stated for every real $T_{\mathrm{SEC}}^{(0)}$; reason: the bound needs no sign condition on $T_{\mathrm{SEC}}^{(0)}$, and the case $T_{\mathrm{SEC}}^{(0)}>0$ is the paper's statement.
-- source:
--   arXiv:2604.19481v1, Proposition 4, Eq. (9) and proof, pp. 32-33; reload assumption p. 32

import Mathlib
import Definitions.hex_14.hex_bc.Def_WalkingCat_SyncSECTime

namespace WalkingCat

open MeasureTheory

/-- Proposition 4 (arXiv:2604.19481v1, pp. 32-33). `N ≥ 1` synchronized memory blocks on a
probability space; block `i` executes `M i` loss-triggered reload rounds in one SEC, with
`E[M i] = m_reload` for every `i`; each reload adds at most `3/20` POC, so the completion time
`C i` of block `i` satisfies `0 ≤ C i ≤ T₀ + (3/20) M i`, `T₀` the nominal SEC time. Then the
synchronized SEC time `E[max_i C i]` is at most `T₀ + (3/20) N m_reload` (Eq. (9)), and, when
`T₀ > 0`, the relative overhead is at most `3 N m_reload / (20 T₀)`. -/
theorem proposition_4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ) [NeZero N] (M : Fin N → Ω → ℕ)
    (hM_int : ∀ i, Integrable (fun ω => (M i ω : ℝ)) P)
    (m_reload : ℝ) (hm : ∀ i, ∫ ω, (M i ω : ℝ) ∂P = m_reload)
    (T₀ : ℝ) (C : Fin N → Ω → ℝ) (hC_meas : ∀ i, Measurable (C i))
    (hC_nonneg : ∀ i ω, 0 ≤ C i ω)
    (hC_le : ∀ i ω, C i ω ≤ T₀ + 3 / 20 * (M i ω : ℝ)) :
    syncSECTime P C ≤ T₀ + 3 / 20 * (N : ℝ) * m_reload ∧
      (0 < T₀ → (syncSECTime P C - T₀) / T₀ ≤ 3 * (N : ℝ) * m_reload / (20 * T₀)) := by sorry

end WalkingCat
