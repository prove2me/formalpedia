-- Prove2me | Theorems.hex_85.hex_37.Thm_QReverseShannon_variable_entropy_channel
-- name    : QReverseShannon.variable_entropy_channel
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:42.09765+00:00
-- url     : https://prove2.me/theorems/8537e101-844a-529e-b832-bebbbab31334
-- title:
--   Variable-entropy channel — $C_E(M_d)=1$ and $\Delta_{\mathrm{sim}}(M_d)=\log(d+1)-1$
-- statement:
--   For every $d\ge1$, the variable-entropy channel $M_d$ satisfies $C_E(M_d)=1$ and $\Delta_{\mathrm{sim}}(M_d)=\log_2(d+1)-1$, with $C_E$ the formula (2)-(3) and $\Delta_{\mathrm{sim}}$ Definition 4.
--
--   Differences from the source:
--   - encoding: the channel M_d (measure, then output |0⟩⟨0| or the maximally mixed state on |1⟩..|d⟩) → M_d given by its feedback isometry M_{d,F} of p. 14, whose Tr_E is M_d; reason: C_E and Δ_sim depend only on the channel (any isometric extension gives the same entropies)
--   - encoding: 'for any d' → 1 ≤ d; reason: M_d is undefined at d = 0 (1/d)
--   - reading: C_E(M_d) (footnote 7 argues operationally) → C_E as the formula (2)-(3); reason: C_E is defined by (2) on p. 2
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Sec. II-B and footnote 7, p. 10

import Definitions.hex_de.hex_1c.Def_QReverseShannon_Quantum
import Definitions.hex_7c.hex_f4.Def_QReverseShannon_Examples

/-!
Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Sec. II-B and footnote 7, p. 10: "For
any d, `C_E(M_d) = 1`, but `Δ_sim(M_d) = log(d+1) − 1`, which is asymptotically larger as d grows."
-/

namespace QReverseShannon

/-- **The variable-entropy channel.** For every `d ≥ 1`, `C_E(M_d) = 1` and
`Δ_sim(M_d) = log₂(d + 1) − 1`, with `C_E` the formula (2)-(3) and `Δ_sim` Definition 4. -/
theorem variable_entropy_channel (d : ℕ) (hd : 1 ≤ d) :
    CE (isoMd d) = 1 ∧ DeltaSim (isoMd d) = Real.logb 2 (d + 1) - 1 := by sorry

end QReverseShannon
