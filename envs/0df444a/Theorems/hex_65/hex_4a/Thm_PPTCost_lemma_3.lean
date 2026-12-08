-- Prove2me | Theorems.hex_65.hex_4a.Thm_PPTCost_lemma_3
-- name    : PPTCost.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:45.422487+00:00
-- url     : https://prove2.me/theorems/654a486a-7bd0-5577-a94c-12b296f6d7e4
-- title:
--   Lemma 3 — $C_{ppt}(\sigma_a)=LN(\sigma_a)=D_{ppt}(\sigma_a)$ for the anti-symmetric Werner state
-- statement:
--   For every $d\ge2$, the anti-symmetric Werner state $\sigma_a=(\mathbb 1-F)/(d(d-1))$ on $\mathbb C^d\otimes\mathbb C^d$ satisfies
--   $$C_{ppt}(\sigma_a)=LN(\sigma_a)=D_{ppt}(\sigma_a),$$
--   where $C_{ppt}$ is the PPT-entanglement cost (asymptotically exact preparation in trace norm), $D_{ppt}$ the PPT-distillable entanglement and $LN(\rho)=\log_2\operatorname{tr}|\rho^\Gamma|$. Entanglement manipulation of $\sigma_a$ under PPT-operations is therefore asymptotically reversible.
--
--   Differences from the source:
--   - reading: C_ppt(ρ) = inf{ r : lim … = 0 } and D_ppt(ρ) = sup{ r : lim … = 1 } over real r → rates r ≥ 0; reason: rates count ebits; for σ_a no rate r < 0 is achievable for the cost and r = 0 is always achievable for distillation, so the values are unchanged
--   - reading: Φ(2^{rn}) for non-integer 2^{rn} → Φ(⌈2^{rn}⌉) for the cost, Φ(⌊2^{rn}⌋) for distillation; reason: Φ(K) needs an integer K; the rounding does not change the infimum or supremum
--   - reading: PPT-operations: maps sending PPT states to PPT states (p. 1); CPTP with Γ∘Ψ∘Γ positive (proof, p. 2) → CPTP maps Ψ with Γ∘Ψ∘Γ completely positive (published IsCPPTChannel); reason: the paper follows Rains [12], whose PPT-operations are this class; it is the class of the proof's map
--   - encoding: lim_n inf_Ψ tr|ρ^{⊗n} − Ψ(Φ)| = 0 and lim_n sup_Ψ tr[Ψ(ρ^{⊗n})Φ] = 1 → for every ε > 0, for all large n some PPT-operation has error < ε (resp. fidelity > 1 − ε); reason: equivalent: an infimum is < ε iff some value is, and the fidelity of a channel output with Φ(K) is at most 1
--   - encoding: Werner states in a d × d-dimensional system → d ≥ 2; reason: the denominator d(d−1) of σ_a vanishes at d = 1
--   - encoding: real-valued C_ppt, D_ppt and LN → EReal (C_ppt as an infimum with empty set ↦ +∞, D_ppt as a supremum, log₂ via ENNReal.log); reason: Lean convention; at σ_a every value is finite and agrees with the real one
-- source:
--   K. Audenaert, M. B. Plenio, J. Eisert, The entanglement cost under operations preserving the positivity of partial transpose, arXiv:quant-ph/0207146v1, Lemma 3, p. 4 (PDF p. 4)

import Mathlib
import Definitions.hex_61.hex_88.Def_QAlgorithms_Papers_Independent_Extend50_P16
import Definitions.hex_57.hex_05.Def_PPTCost_Rates
import Definitions.hex_d1.hex_76.Def_PPTCost_Werner

open QAlgorithms.Papers.Independent.Extend50.P16 (bipartiteLogNegativity)

namespace PPTCost

/-- **Lemma 3 (arXiv:quant-ph/0207146v1, p. 4).** For every `d ≥ 2`, the anti-symmetric Werner
state `σ_a = (𝟙 − F)/(d(d−1))` on `ℂ^d ⊗ ℂ^d` has PPT-entanglement cost equal to its logarithmic
negativity, and this coincides with its PPT-distillable entanglement:
`C_ppt(σ_a) = LN(σ_a) = D_ppt(σ_a)`. -/
theorem lemma_3 (d : ℕ) (hd : 2 ≤ d) :
    pptCost (antisymmetricWerner d) = bipartiteLogNegativity (antisymmetricWerner d) ∧
      pptDistillable (antisymmetricWerner d) = bipartiteLogNegativity (antisymmetricWerner d) := by sorry

end PPTCost
