-- Prove2me | Theorems.hex_52.hex_47.Thm_ZCDPtoGDP_Sharp_Aux_bern_renyi
-- name    : ZCDPtoGDP.Sharp.Aux.bern_renyi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:08.101256+00:00
-- url     : https://prove2.me/theorems/52473fa8-c789-5d45-b073-69e65936d24b
-- title:
--   Rényi divergence between two Bernoulli laws
-- statement:
--   For $p,q\in[0,1]$, $\mathrm{Bern}(p)$ is a probability measure on $\{0,1\}$, and for every order $\eta>1$
--   $$D_\eta(\mathrm{Bern}(p)\,\|\,\mathrm{Bern}(q))=\frac1{\eta-1}\log\Big(p^\eta q^{1-\eta}+(1-p)^\eta(1-q)^{1-\eta}\Big),$$
--   where the expression inside the logarithm is computed in $[0,\infty]$ with the conventions $0^\eta=0$, $0^{1-\eta}=+\infty$ and $0\cdot\infty=0$. In particular the divergence is $+\infty$ when $q=0<p$ or $p<1=q$.
--
--   This is eq. (8) of the paper, extended to the boundary cases that arise in the Bernoulli reduction of Appendix B.1.
--
--   **Formalization Note** $D_\eta$ is the platform definition `renyiDiv` (valued in `EReal`), and the logarithm is `ENNReal.log`.
-- source:
--   Chen, Pandey, Awan, Optimal Conversion from Zero-Concentrated to Gaussian Differential Privacy, STOC 2027 submission #235, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/235.pdf, App. B.1.2, eq. (8), p. 14

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZCDPtoGDP.Sharp.Aux
open ZCDPtoGDP.Sharp

theorem bern_renyi (p q η : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hη : 1 < η) :
    IsProbabilityMeasure (bern p) ∧
    renyiDiv η (bern p) (bern q) = (((η - 1)⁻¹ : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal p ^ η * ENNReal.ofReal q ^ (1 - η) +
        ENNReal.ofReal (1 - p) ^ η * ENNReal.ofReal (1 - q) ^ (1 - η)) := by sorry

end ZCDPtoGDP.Sharp.Aux
