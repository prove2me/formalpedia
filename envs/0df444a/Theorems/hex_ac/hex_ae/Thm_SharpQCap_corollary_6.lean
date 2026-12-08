-- Prove2me | Theorems.hex_ac.hex_ae.Thm_SharpQCap_corollary_6
-- name    : SharpQCap.corollary_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:47.013009+00:00
-- url     : https://prove2.me/theorems/acae1f9c-3496-55ff-a54f-82c55a49c542
-- title:
--   Corollary 6 (erasure channel) — $Q_{\exp}^{(\dagger)}(\mathcal E_{p,d})=Q(\mathcal E_{p,d})=\max\{1-2p,0\}\log d$
-- statement:
--   For every dimension $d\ge1$ and every $p\in[0,1]$, the $d$-dimensional erasure channel $\mathcal E_{p,d}(\rho)=(1-p)\rho\oplus p\,\mathrm{Tr}(\rho)|e\rangle\langle e|$ satisfies
--   $$Q_{\exp}^{(\dagger)}(\mathcal E_{p,d})=Q(\mathcal E_{p,d})=\max\{1-2p,0\}\log_2d.$$
--
--   Differences from the source:
--   - encoding: the d-dimensional erasure channel → d : ℕ with 1 ≤ d; output ℂ^d ⊕ ℂ|e⟩ indexed by Option (Fin d); reason: a d-dimensional input space has d ≥ 1; excludes only the undefined 0-dimensional case
--   - encoding: capacities, lim inf and lim sup as extended real numbers → EReal sSup/sInf, lim inf/lim sup of the coerced real sequences; reason: Lean convention; same values, no junk value of a real sup/inf
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Corollary 6, p. 6

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Definitions.hex_21.hex_38.Def_SharpQCap_Examples

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Corollary 6, p. 6:
"Corollary 6 (Erasure channel). Let `E_{p,d}(ρ) := (1 − p)ρ ⊕ p Tr(ρ)|e⟩⟨e|` (39) be the
`d`-dimensional erasure channel, with `|e⟩` an erasure flag orthogonal to the input space. Then for
every `p ∈ [0, 1]`, `Q_exp(†)(E_{p,d}) = Q(E_{p,d}) = max{1 − 2p, 0} log d` (40)."
-/

namespace SharpQCap

/-- **Corollary 6** (erasure channel): exponential strong converse at the capacity
`max{1 − 2p, 0} log d` for every `p ∈ [0, 1]` and every dimension `d ≥ 1`. -/
theorem corollary_6 (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Qexp (erasure d p h0 h1) = ((max (1 - 2 * p) 0 * Real.logb 2 d : ℝ) : EReal) ∧
      Qcap (erasure d p h0 h1) = ((max (1 - 2 * p) 0 * Real.logb 2 d : ℝ) : EReal) := by sorry

end SharpQCap
