-- Prove2me | Theorems.hex_80.hex_39.Thm_ExplainInfoDesign_theorem_4_3
-- name    : ExplainInfoDesign.theorem_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:30.659149+00:00
-- url     : https://prove2.me/theorems/8039bdaa-49a1-590e-84b5-a7b9db34f450
-- title:
--   Theorem 4.3 — some uniform-prior binary-utility instance has PoE^rect(I, K) ≤ O(√m (2/e)^m) = O(1/C^m) for all K ≥ 2
-- statement:
--   **Theorem 4.3.** There exists an instance $\mathcal I$ with uniform prior $F$ over $[0,1]^m$ and binary utility function $u$ such that, for any $K\ge2$, $\mathrm{PoE}^{\mathrm{rect}}(\mathcal I,K)\le O\big(\sqrt m(\frac2e)^m\big)=O(1/C^m)$.
--
--   Formally: there are constants $C_0>0$, $C>1$, $C_1>0$ such that for every $m\ge1$, $C_0\sqrt m(2/e)^m\le C_1/C^m$, and some upper semicontinuous binary-valued $u$ on $[0,1]^m$ has, for every $K\ge2$, $\mathrm{OPT}_{\mathcal I}(K)>0$ and $\mathrm{OPT}^{\mathrm{rect}}_{\mathcal I}(K)\le C_0\sqrt m(2/e)^m\,\mathrm{OPT}_{\mathcal I}(K)$ (uniform prior).
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - encoding: PoE as the ratio OPT^·_I(K)/OPT_I(K) and its infimum over the class → a multiplicative bound for every instance of the class plus matching instances with OPT_I(K) > 0; reason: OPT_I(K) can be 0 (u = 0 at every attainable posterior mean); no division by zero
--   - encoding: OPT as a max → real supremum (iSup) over the policies of the class; reason: the values lie in [0, 1], the class is nonempty; attainment is Lemma 4.1 / Corollary 4.1
--   - reading: PoE^rect(I, K) ≤ O(√m (2/e)^m) = O(1/C^m) → ∃ C₀ > 0 uniform in m and K with OPT^rect ≤ C₀ √m (2/e)^m OPT, and ∃ C > 1, C₁ > 0 with C₀ √m (2/e)^m ≤ C₁/C^m for all m ≥ 1; reason: the constant of Appendix C.6 (m!(2/(m+1))^m ≤ √(2πm) e^{1/12} (2/e)^m) is independent of m and K; m ≥ 1 is the dimension range of Section 4
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Theorem 4.3, p. 22 (PDF 23); proof in Appendix C.6

import Mathlib
import Definitions.hex_81.hex_6f.Def_ExplainInfoDesign_Rectangular
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Theorem 4.3** (arXiv:2508.14196v4, p. 22; proof in Appendix C.6). There is an instance `I`
with uniform prior over `[0, 1]^m` and binary utility `u` such that, for any `K ≥ 2`,
`PoE^rect(I, K) ≤ O(√m (2/e)^m) = O(1/C^m)`.

**Formalization Note.** The `O`-constant `C₀` is uniform in `m` and `K` (Appendix C.6:
`U(π^rect)/U(π*) ≤ m! (2/(m+1))^m ≤ √(2πm) e^{1/12} (2/e)^m`); `= O(1/C^m)` is
`C₀ √m (2/e)^m ≤ C₁ / C^m` for some `C > 1`. The ratio is stated multiplicatively with
`OPT_I(K) > 0`. -/
theorem theorem_4_3 :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ C : ℝ, 1 < C ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ m : ℕ, 1 ≤ m →
      C₀ * Real.sqrt m * (2 / Real.exp 1) ^ m ≤ C₁ / C ^ m ∧
      ∃ u : (Fin m → ℝ) → ℝ, IsUtility (cube m) u ∧ IsBinary (cube m) u ∧
        ∀ K : ℕ, 2 ≤ K → 0 < OPT (unifCube m) u K ∧
          OPTrect (unifCube m) u K ≤ C₀ * Real.sqrt m * (2 / Real.exp 1) ^ m * OPT (unifCube m) u K := by sorry

end ExplainInfoDesign
