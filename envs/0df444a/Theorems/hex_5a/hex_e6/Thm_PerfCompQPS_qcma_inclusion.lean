-- Prove2me | Theorems.hex_5a.hex_e6.Thm_PerfCompQPS_qcma_inclusion
-- name    : PerfCompQPS.qcma_inclusion
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:18.799896+00:00
-- url     : https://prove2.me/theorems/5ae60265-e828-55de-bfdb-8d4dc66b2ed7
-- title:
--   QCMA[c, s] ⊆ QCMA[1, 1 − (1 − s)²(c − s)²/16] (alternative proof of QCMA = QCMA₁)
-- statement:
--   Over $\mathcal G=\{H,X,\mathrm{Toffoli},S\}$, for all reals $0\le s<c\le1$ with $c$ efficiently computable (the integer $\lceil 2^n c\rceil$ is computable in binary in time polynomial in $n$): $\mathrm{QCMA}_{\mathcal G}(c,s)\subseteq\mathrm{QCMA}_{\mathcal G}\big(1,\,1-(1-s)^2(c-s)^2/16\big)$.
--
--   Differences from the source:
--   - reading: QCMA[c, s] without a gate set (p. 7) → QCMA over 𝒢 = {H, X, Toffoli, S}; reason: the construction encodes α = (1 + p_z)/4 with h + 2 fractional bits, h the number of Hadamard gates (p. 7), which needs the entries of M in 2^{−h}ℤ[i] of the gate set of Section 2.1
--   - reading: c, s with no stated range or computability → reals 0 ≤ s < c ≤ 1, c polynomial-time computable (⌈2ⁿc⌉ computable in binary in time poly(n)); reason: the bound is meaningful only for c > s; the new verifier checks (1 + c)/4 ≤ α ≤ 1/2 for a witness α with h + 2 fractional bits (pp. 7-8), which is the comparison of an integer with ⌈2^h c⌉, so it must compute c to h bits; the paper's convention for such parameters is "efficiently computable functions" (Definition 4.1, p. 16); every rational c and every efficiently computable real c (e.g. 1/√2) is covered
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, QCMA[c, s] ⊆ QCMA[1, 1 − (1 − s)²(c − s)²/16] (Section 1.4, PDF 7), p. 7

import Definitions.hex_d4.hex_2b.Def_PerfCompQPS_QAMQCMA
import Definitions.hex_22.hex_f5.Def_QAlgorithms_ClassicalBinaryEncoding

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PolyTimeComputable)

/-- Section 1.4 (pp. 7-8): `QCMA[c, s] ⊆ QCMA[1, 1 − (1 − s)²(c − s)²/16]` over `𝒢`, for all reals
`0 ≤ s < c ≤ 1` with `c` efficiently computable: the upper dyadic approximation `⌈2ⁿ c⌉` is
computable (in binary) in time polynomial in `n` (given `n` as the length of the input). -/
theorem qcma_inclusion (c s : ℝ)
    (hc_comp : PolyTimeComputable
      (fun u : Str => QAlgorithms.LocalHamiltonian.encBin ⌈(2 : ℝ) ^ u.length * c⌉₊))
    (hs : 0 ≤ s) (hsc : s < c) (hc : c ≤ 1) :
    QCMAClass Gq c s ⊆ QCMAClass Gq 1 (1 - (1 - s) ^ 2 * (c - s) ^ 2 / 16) := by sorry

end PerfCompQPS
