-- Prove2me | Theorems.hex_88.hex_80.Thm_ContractMechDesigner_lemma_C_9
-- name    : ContractMechDesigner.lemma_C_9
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:03.969576+00:00
-- url     : https://prove2.me/theorems/8880ffa8-3ae4-5c8f-b1e6-9caeffd74a94
-- title:
--   Lemma C.9 (corrected: $U_{\mathrm{fb}}=\mathbb E[w^+]$) — the truncated equal-revenue law maximizes the single-agent first-best benchmark
-- statement:
--   Let $F$ be regular with support $[\underline w,\bar w]$, $0\le\underline w\le\bar w\le r$, and monopoly revenue $R^*\in[\underline w,\bar w]$. Then $\mathbb E_{w\sim F}[w^+]\le\mathbb E_{w\sim F^\dagger}[w^+]$, where $F^\dagger$ is the truncated equal-revenue law with monopoly revenue $R^*$ and top $\bar w$ (Definition C.3).
--
--   Differences from the source:
--   - correction: Definition 4.2: $U_{\mathrm{fb}}=\mathbb E[\max_i w_i]$ → $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$ (`firstBest`); reason: the sentence after Definition 4.2 (p. 18) and every proof (pp. 38, 40, 44, 47) use $\mathbb E[(w_{\max})^+]$; the two differ when contributions can be negative
--   - reading: monopoly revenue $\max_p p(1-F(p))$ → $\sup_{p\in\mathrm{supp}F}p\Pr[v\ge p]$; reason: the posted-price revenue; equal to the printed one except at a right-endpoint atom (Assumption 2.3)
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Lemma C.9, p. 38 (PDF 39)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Lemma C.9, p. 38 (PDF 39): among regular distributions with support `[w, w̄]`
(`0 ≤ w ≤ w̄ ≤ r`) and monopoly revenue `R* ∈ [w, w̄]`, the truncated equal-revenue distribution with
monopoly revenue `R*` (Definition C.3) has the largest first-best benchmark for a single agent:
`E_{F}[(w)^+] ≤ E_{F†}[(w)^+]`. -/
theorem lemma_C_9 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hreg : IsRegular μ)
    (w wbar r R : ℝ) (hw : 0 ≤ w) (hww : w ≤ wbar) (hwr : wbar ≤ r)
    (hsupp : μ.support = Icc w wbar) (hR : monopolyRevenue μ = R) (hRlo : w ≤ R)
    (hRhi : R ≤ wbar) :
    firstBest μ 1 ≤ firstBest (truncEqualRevenue R wbar) 1 := by sorry

end ContractMechDesigner
