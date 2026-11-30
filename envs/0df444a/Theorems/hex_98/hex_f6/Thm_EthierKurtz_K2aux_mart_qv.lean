-- Prove2me | Theorems.hex_98.hex_f6.Thm_EthierKurtz_K2aux_mart_qv
-- name    : EthierKurtz.K2aux.mart_qv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:30:47.987154+00:00
-- url     : https://prove2.me/theorems/98f6c8b0-48ba-547c-a1c4-205a0e887a8f
-- title:
--   Second moments of martingale increments via the compensator
-- statement:
--   Let $M^1,\dots,M^d$ be real martingales with respect to $(\mathcal F_t)$, and let $A^{ij}$ be processes such that each $M^iM^j-A^{ij}$ is a martingale. Let $F\in\mathcal F_0$ be such that off $F$ all processes are constant in time, and assume $\mathbf 1_F A^{ij}_u$ is integrable for every $u$. Then for $u\le v$ and every $i$, both $(M^i_v-M^i_u)^2$ and $A^{ii}_v-A^{ii}_u$ are integrable, and
--
--   $$
--   \mathbb E\big[(M^i_v-M^i_u)^2\big]=\mathbb E\big[A^{ii}_v-A^{ii}_u\big].
--   $$
--
--   This is the second-moment identity for increments of a martingale whose quadratic-variation compensator is $A$. Here it is used to control $\sum_k|\Delta M_k|^2$ in the grid Taylor expansion.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 7, Theorem 4.1 (proof of the localized generator identity, pp. 354-356)

import Mathlib
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

theorem mart_qv {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (Mh : Fin d → ℝ≥0 → Ω → ℝ) (Ah : Fin d → Fin d → ℝ≥0 → Ω → ℝ) (F : Set Ω)
    (hF : MeasurableSet[ℱ 0] F)
    (hMF : ∀ i u w, w ∉ F → Mh i u w = Mh i 0 w)
    (hAF : ∀ i j u w, w ∉ F → Ah i j u w = Ah i j 0 w)
    (hMm : ∀ i, Martingale (Mh i) ℱ P)
    (hYm : ∀ i j, Martingale (fun u w => Mh i u w * Mh j u w - Ah i j u w) ℱ P)
    (hAint : ∀ i j u, Integrable (F.indicator (Ah i j u)) P) (i : Fin d) {u v : ℝ≥0}
    (huv : u ≤ v) :
    Integrable (fun w => (Mh i v w - Mh i u w) ^ 2) P ∧
    ∫ w, (Mh i v w - Mh i u w) ^ 2 ∂P = ∫ w, (Ah i i v w - Ah i i u w) ∂P ∧
    Integrable (fun w => Ah i i v w - Ah i i u w) P := by sorry
