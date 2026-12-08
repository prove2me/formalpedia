-- Prove2me | Theorems.hex_75.hex_4a.Thm_DiasRalphCVRepeater_nla_truncation
-- name    : DiasRalphCVRepeater.nla_truncation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:29.139678+00:00
-- url     : https://prove2.me/theorems/754ab604-ccc3-5d63-885b-ee84f2941e3e
-- title:
--   One- and two-scissor NLA transformations, eqs. (7), (8), (23)
-- statement:
--   Let $g>0$ and let $v\in\ell^2$ have number-basis coefficients $v_n$. Then:
--
--   1. $\hat\Pi_1=\frac1{\sqrt{g^2+1}}\big(|0\rangle\langle0|+|1\rangle\langle1|\big)$ (23).
--   2. $\hat T_1v=\frac1{\sqrt{g^2+1}}\big(v_0|0\rangle+g\,v_1|1\rangle\big)$ (7). All higher-order terms are truncated: $\hat T_1|n\rangle=0$ for $n\ge2$.
--   3. $\hat T_2v=\frac1{g^2+1}\big(v_0|0\rangle+g\,v_1|1\rangle+\tfrac12g^2v_2|2\rangle\big)$ (8), so $\hat T_2|n\rangle=0$ for $n\ge3$.
--
--   Differences from the source:
--   - reading: T̂₁(α|0⟩ + β|1⟩) and T̂₂(α|0⟩ + β|1⟩ + γ|2⟩), 'with all higher order terms truncated' → T̂₁v and T̂₂v for every v ∈ l²; reason: the page states that the higher terms are truncated, i.e. T̂_N|n⟩ = 0 for n > N; the printed inputs are the cases v = α|0⟩ + β|1⟩ (+ γ|2⟩)
--   - encoding: single-mode states and operators on the Fock space l²(ℕ); D(γ) = exp(γa† − γ̄a) → coefficient vectors ℕ → ℂ in the number basis; D(γ) through the published Fock matrix Dependency50.P39.displacementMatrix (normal-ordered, D(γ)|0⟩ = |γ⟩), coherent states through Dependency50.P39.coherentCoefficient; reason: the number basis is an orthonormal basis of l²; same states and operators, no photon-number cutoff
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, One- and two-scissor NLA transformations, eqs. (7), (8), (23) (pp. 4-7, unlabelled), p. 5

import Mathlib
import Definitions.hex_66.hex_0d.Def_DiasRalphCVRepeater_Fock
import Definitions.hex_ca.hex_56.Def_DiasRalphCVRepeater_NLA

namespace DiasRalphCVRepeater

/-- arXiv:1611.02794v1, eqs. (7), (8), (23) (pp. 4-7): for `g > 0` and every `v ∈ ℓ²`,
(a) `Π̂₁ = (g²+1)^{-1/2}(|0⟩⟨0| + |1⟩⟨1|)`;
(b) `T̂₁ v = (g²+1)^{-1/2}(v₀|0⟩ + g v₁|1⟩)` (all higher terms truncated);
(c) `T̂₂ v = (g²+1)^{-1}(v₀|0⟩ + g v₁|1⟩ + ½ g² v₂|2⟩)`. -/
theorem nla_truncation (g : ℝ) (hg : 0 < g) :
    (∀ n : ℕ, truncPi g 1 n = if n ≤ 1 then 1 / Real.sqrt (g ^ 2 + 1) else 0) ∧
    (∀ v : ℕ → ℂ, Summable (fun n => ‖v n‖ ^ 2) →
      nla g 1 v = ((1 / Real.sqrt (g ^ 2 + 1) : ℝ) : ℂ) •
        (v 0 • numState 0 + ((g : ℂ) * v 1) • numState 1)) ∧
    (∀ v : ℕ → ℂ, Summable (fun n => ‖v n‖ ^ 2) →
      nla g 2 v = ((1 / (g ^ 2 + 1) : ℝ) : ℂ) •
        (v 0 • numState 0 + ((g : ℂ) * v 1) • numState 1 +
          ((1 / 2 : ℂ) * (g : ℂ) ^ 2 * v 2) • numState 2)) := by sorry

end DiasRalphCVRepeater
