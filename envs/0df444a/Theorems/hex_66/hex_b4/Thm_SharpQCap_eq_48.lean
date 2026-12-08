-- Prove2me | Theorems.hex_66.hex_b4.Thm_SharpQCap_eq_48
-- name    : SharpQCap.eq_48
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:51.575482+00:00
-- url     : https://prove2.me/theorems/66b46a37-bf8e-5ee1-9027-ba7113213e5e
-- title:
--   Eq. (48) — Pauli-channel bound $Q_{\exp}^{(\dagger)}(\Lambda_p)\le U_P(p)$: $0$ if antidegradable, $1-\beta(p)$ otherwise
-- statement:
--   Let $p=(p_0,p_1,p_2,p_3)$ be a probability vector with $p_0\ge p_i>0$ for $i=1,2,3$, $\Lambda_p(\rho)=\sum_{i=0}^3p_i\sigma_i\rho\sigma_i$ the qubit Pauli channel and $\beta(p)=\sum_{1\le i<j\le3}(\sqrt{p_i}+\sqrt{p_j})^2$. Then
--   $$Q_{\exp}^{(\dagger)}(\Lambda_p)\le U_P(p)=\begin{cases}0,&\Lambda_p\text{ antidegradable},\\1-\beta(p),&\Lambda_p\text{ not antidegradable}.\end{cases}$$
--
--   Differences from the source:
--   - encoding: capacities, lim inf and lim sup as extended real numbers → EReal sSup/sInf, lim inf/lim sup of the coerced real sequences; reason: Lean convention; same values, no junk value of a real sup/inf
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Eq. (48) (Pauli-channel bound), p. 8

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Definitions.hex_21.hex_38.Def_SharpQCap_Examples

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Eq. (48), p. 8:
"For a qubit Pauli channel `Λ_p(ρ) = ∑_{i=0}^3 pᵢσᵢρσᵢ` with `p₀ ≥ pᵢ > 0` for `i = 1, 2, 3`, set
`β(p) := ∑_{1≤i<j≤3} (√pᵢ + √pⱼ)²` (47). … `Q_exp(†)(Λ_p) ≤ U_P(p) = 0` if `Λ_p` is antidegradable,
`1 − β(p)` if `Λ_p` is not antidegradable (48)."

`p` is a probability vector (`∑ pᵢ = 1`); the nonnegativity of every `pᵢ` needed to build `Λ_p`
follows from `p₀ ≥ p₁ > 0` and `pᵢ > 0` and is proved inline.
-/

namespace SharpQCap

/-- **Eq. (48)** (Pauli-channel bound). -/
theorem eq_48 (p : Fin 4 → ℝ) (hs : ∑ i, p i = 1) (hpos : ∀ i : Fin 4, i ≠ 0 → 0 < p i)
    (hmax : ∀ i : Fin 4, i ≠ 0 → p i ≤ p 0) :
    let Λ := pauliChannel p (fun i => by
      by_cases h : i = 0
      · subst h; exact (hpos 1 (by decide)).le.trans (hmax 1 (by decide))
      · exact (hpos i h).le) hs
    (IsAntidegradable Λ → Qexp Λ ≤ 0) ∧
      (¬ IsAntidegradable Λ → Qexp Λ ≤ ((1 - beta p : ℝ) : EReal)) := by sorry

end SharpQCap
