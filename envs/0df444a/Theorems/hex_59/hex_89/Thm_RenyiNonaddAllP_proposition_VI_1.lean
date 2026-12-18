-- Prove2me | Theorems.hex_59.hex_89.Thm_RenyiNonaddAllP_proposition_VI_1
-- name    : RenyiNonaddAllP.proposition_VI_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:59.035486+00:00
-- url     : https://prove2.me/theorems/5989061d-f276-5aba-b591-ce3eacfd3982
-- title:
--   Proposition VI.1: $2\min_{K_{182,t}}S_1-S_1(\lambda^{\mathrm{Bell}}_{182,t})>477/10^6$ at $t=27/100000$; $k_{\mathrm{high}}(1)\le182$
-- statement:
--   For $k=182$ and $t=27/100000$,
--   $$2\min_{\sigma\in K_{182,t}}S_1(\sigma)-S_1(\lambda^{\mathrm{Bell}}_{182,t})>\frac{477}{10^6},\qquad(71)$$
--   where $S_1(\lambda^{\mathrm{Bell}}_{182,t})=-\alpha\log\alpha-(182^2-1)\beta\log\beta$ with $\alpha,\beta$ of (40)-(41). In particular $k_{\mathrm{high}}(1)\le182$ for $k_{\mathrm{high}}$ of (70).
--
--   Differences from the source:
--   - encoding: min_{σ ∈ K_{k,t}} (a minimum) → sInf of the image (minK / sInf); reason: the set is compact and nonempty for 0 < t < 1 and the function is continuous, so the infimum is the attained minimum; values are bounded below by 0
--   - encoding: k_high(p) ∈ ℕ ∪ {+∞}, min ∅ = +∞ → khigh p : ℕ∞ = sInf of the admissible k (sInf ∅ = ⊤); reason: same value
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Proposition VI.1, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- **Proposition VI.1** (arXiv:2607.15210v2, p. 12). For `k = 182` and `t = 27/100000`,
`2 min_{σ ∈ K_{182,t}} S_1(σ) − S_1(λ^Bell_{182,t}) > 477/10⁶` (71). In particular `k_high(1) ≤ 182`. -/
theorem proposition_VI_1 :
    2 * minK 1 182 (27 / 100000) - renyiM 1 (lamBell 182 (27 / 100000)) > 477 / 10 ^ 6 ∧
      khigh 1 ≤ 182 := by sorry

end RenyiNonaddAllP
