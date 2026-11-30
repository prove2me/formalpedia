-- Prove2me | Theorems.hex_ad.hex_03.Thm_BatchMaxService_Metric_phaseTrace_families
-- name    : BatchMaxService.Metric.phaseTrace_families
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:11:39.697621+00:00
-- url     : https://prove2.me/theorems/ad03d214-5e9a-54a0-a229-57e5d4e118e8
-- title:
--   Two certificate families from a phase trace
-- statement:
--   Let $(s_{h-1},p_{h-1},P_h,\alpha_h,b_h,p_h)_{h=1}^H$ be a phase trace for input $I$, and put $\tau_h=\alpha_h+b_h$. Then the groups $G_h=\{p_{h-1}\}\cup P_h$ (with $p_0$ the free initial dummy), with certificate values $C_h=b_h$ and windows $I_h=(\tau_{h-2},\tau_h]$ ($I_1=[0,\tau_1]$, $I_2=[0,\tau_2]$), split into the odd-indexed and the even-indexed family, and each family is admissible for Theorem 3.3: its groups are disjoint, nonempty, lie in their windows, and satisfy $0\le C_h\le|I_h|$ and $C_h\le\mathrm{ST}_X(\{x(q):q\in G_h\})$. Moreover
--   $$\sum_{h\ \mathrm{odd}}C_h+\sum_{h\ \mathrm{even}}C_h=\sum_{h=1}^H b_h.$$
--
--   This is the construction of Section 4.2 that feeds Corollary 3.4.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Section 4.2 (printed pp. 9-11), proof of Proposition 5.6 (printed p. 18)

import Mathlib
import Definitions.hex_6e.hex_fb.Def_BatchMaxService_Metric_PhaseTrace

namespace BatchMaxService.Metric

/-- Odd and even phases give two admissible certificate families (Section 4.2):
    group `h` is `{p_{h-1}} ∪ P_h` with window `(τ_{h-2}, τ_h]` and value `b_h`. -/
theorem phaseTrace_families {n : ℕ} [MetricSpace (Fin n)] (I : RequestInput n)
    (phs : List (PhaseRecord n)) (h : PhaseTrace I phs) :
    ∃ fam : Bool → List CertificateGroup, (∀ b, ValidFamily I (fam b)) ∧
      certificateSum (fam false) + certificateSum (fam true) = (phs.map PhaseRecord.wait).sum := by sorry

end BatchMaxService.Metric
