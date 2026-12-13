-- Prove2me | Theorems.hex_bc.hex_93.Thm_PrivCapNonAdd_depol_gap
-- name    : PrivCapNonAdd.depol_gap
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:36.118504+00:00
-- url     : https://prove2.me/theorems/bc93f713-63c6-50bb-8892-0085848e3ac3
-- title:
--   Depolarizing channel: $Q_E(\mathcal D_q)-C(\mathcal D_q)\to\frac12H(q,1-q)$ as $d\to\infty$ (p. 3)
-- statement:
--   For every $q\in[0,1]$, let $\mathcal D_q(\rho)=(1-q)\rho+q\frac1d\mathbb 1$ be the depolarizing channel on $\mathbb C^d$. Then
--   $$\lim_{d\to\infty}\big(Q_E(\mathcal D_q)-C(\mathcal D_q)\big)=\tfrac12H(q,1-q),$$
--   where $H(q,1-q)=-q\log_2q-(1-q)\log_2(1-q)$ is the binary entropy, $C$ is the classical capacity (2) and $Q_E$ is given by the BSST formula.
--
--   Differences from the source:
--   - reading: for large d, the gap becomes asymptotically ½H(q, 1 − q) → for each fixed q ∈ [0, 1], Q_E(D_q) − C(D_q) tends to ½H(q, 1 − q) as d → ∞; reason: 'asymptotically' for a quantity with a finite limit; the paper's plot (p. 8) shows the gap as a function of q for several d
--   - reading: Q_E(N), the entanglement-assisted quantum capacity of N [21] → QE: the BSST formula max_ρ ½[H(ρ) + H(N(ρ)) − H((id ⊗ N)φ_ρ)] with the canonical purification φ_ρ; reason: the paper uses Q_E only through this formula, quoted from [21] on p. 3; the operational theorem of [21] is not part of the mission
--   - encoding: max over finite ensembles {p_i, ρ_i} (χ, P^(1)) or over states ρ (Q^(1), Q_E) → sSup of the set of attained values (sSup of a nonempty set bounded above by log2 of the output dimension); reason: the maximum, where attained, is the supremum; no default value of sSup enters, since each set is nonempty for a nonzero input space and bounded above
--   - encoding: C = lim_n χ(N^{⊗n})/n, P = lim_n P^(1)(N^{⊗n})/n, Q = lim_n Q^(1)(N^{⊗n})/n (Eqs. (2)–(4)) → capC, capP, capQ: the supremum over n ≥ 1 of the same ratios; reason: each single-letter quantity is superadditive on tensor powers (product ensembles), so by Fekete's lemma the limit exists and equals the supremum; the statement never uses the default value of a limit
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, Depolarizing-channel gap ½H(q, 1 − q) (p. 3), p. 3

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_8e.hex_fc.Def_PrivCapNonAdd_Examples

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- arXiv:0903.4308v2, p. 3: for the depolarizing channel `𝒟_q(ρ) = (1 − q)ρ + q 𝟙/d` on `ℂ^d`,
`q ∈ [0, 1]`, the gap `Q_E(𝒟_q) − C(𝒟_q)` tends to `½ H(q, 1 − q)` as `d → ∞`
(`H(q, 1 − q)` the binary entropy in bits). -/
theorem depol_gap (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Tendsto (fun d : ℕ => QE (channelOf (krausIso (depolKraus q d))) - (depol q d).capC) atTop
      (𝓝 (binEntropy q / 2)) := by sorry

end PrivCapNonAdd
