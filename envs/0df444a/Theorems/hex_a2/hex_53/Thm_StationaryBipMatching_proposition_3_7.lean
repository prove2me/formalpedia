-- Prove2me | Theorems.hex_a2.hex_53.Thm_StationaryBipMatching_proposition_3_7
-- name    : StationaryBipMatching.proposition_3_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:24:16.037188+00:00
-- url     : https://prove2.me/theorems/a2533cff-bde0-513c-831c-e73ac1f9ec49
-- title:
--   Proposition 3.7 — a polynomial-time algorithm beats 1 − 1/e on ε-VWHC instances
-- statement:
--   There is a constant $\zeta>0$, independent of $\varepsilon$, such that for every boost function $b$ there is a non-negative continuous $f$ with $f(0)=0$ and, for every $\varepsilon\in(0,0.1)$ and $\varepsilon'>0$ with $b(\varepsilon')=2\varepsilon$, a polynomial-time algorithm with approximation ratio at least $(1-f(\varepsilon))(1-1/e+\zeta)$ against $\mathrm{OPT}_{\rm on}$ on $\varepsilon$-VWHC instances. The algorithm receives the fixed optimal (TLPon) solution $x$ (computable in polynomial time, Claim 2.2) and $\varepsilon,\varepsilon'$ as inputs, its policy is admissible, and the instance is $\varepsilon$-VWHC for that $x$.
--
--   Differences from the source:
--   - generalization: b, the boost function of Observations 3.1–3.3 → every b continuous and strictly increasing on [0,∞) with b(0) = 0, with f depending on b; reason: the proof uses only ε' = b⁻¹(2ε) → 0 as ε → 0; the Observations' b is one such function
--   - generalization: the algorithm solves (TLPon) and works with the solution it finds → the algorithm receives an optimal (TLPon) solution x (and ε, ε') as real inputs and must succeed for every optimal x for which the instance is ε-VWHC; reason: ε-VWHC is defined for the fixed optimal solution of Section 3; composing with Claim 2.2's polynomial-time LP solve gives the paper's algorithm
--   - reading: "polynomial-time algorithm" (no computation model is fixed) → a real-RAM program (exact arithmetic, exp, a convex-optimisation oracle over a separation routine that must be a valid separation oracle) deciding each arrival within C·(m+k+#available+1)^d steps for every oracle, from the instance data, the arriving type, the types of the available nodes and uniform numbers (one persistent coin per available offline node, as Step 2 of Instance Transformation flips at each offline arrival, then fresh coins); reason: (TLPon) has exp coefficients and 2^|I| constraints and is solved through a separation oracle (Appendix C.2), i.e. in the Grötschel–Lovász–Schrijver oracle model
--   - reading: Gain(ALG) = liminf_t ALG[0,t]/t, "expected long-term average reward" → the published averageReward, liminf_t t⁻¹·E[reward on [0,t]]; reason: the paper calls the objective the expected long-term average reward
--   - reading: OPT_on, "the solution of a dynamic program solving Bellman's equations" → the published optimalReward: supremum of averageReward over admissible (non-anticipating) policies; reason: the benchmark is the best online policy's value; attainment is not needed
--   - encoding: offline types I, online types J → Fin m and Fin k, embedded in the published Instance (m+k) with reward 0 within a side; reason: two online nodes are never present together; matching two offline nodes earns 0 and cannot raise a policy's reward, so OPT_on and Gain are unchanged
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Proposition 3.7, p. 12

import Definitions.hex_c5.hex_8f.Def_StationaryBipMatching_OnlineRule

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Proposition 3.7** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Proposition 3.7, p. 12). There exists a constant `ζ > 0`,
independent of `ε`, and a polynomial-time algorithm with approximation ratio at least
`(1 − f(ε))·(1 − 1/e + ζ)` on ε-VWHC instances, for some non-negative continuous `f` with
`f(0) = 0`.

Formalization Note: ε-VWHC (Definition 3.6) depends on the boost function `b` through
`ε' = b⁻¹(2ε)`; the proposition is stated for every admissible `b` (continuous, strictly
increasing on `[0,∞)`, `b(0) = 0`), with `f` depending on `b`. `ε ∈ (0, 0.1)`. The algorithm may
depend on `ε`; it is a real-RAM program that receives `ε`, `ε'` and the fixed optimal (TLPon)
solution `x` of Section 3 (computable in polynomial time by Claim 2.2) as real parameters, and
the instance is ε-VWHC for that `x`. Approximation ratio against `OPT_on`; the policy must be
admissible. -/
theorem proposition_3_7 : ∃ ζ : ℝ, 0 < ζ ∧ ∀ b : ℝ → ℝ, IsBoost b →
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ ε, 0 ≤ f ε) ∧ f 0 = 0 ∧
    ∀ ε ε' : ℝ, 0 < ε → ε < 1 / 10 → 0 < ε' → b ε' = 2 * ε →
      ∃ P : Program, IsPolyTimeMatching P (fun m k => m * k + m + 2) ∧
      ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k) (x : LPSol m k),
        M.IsTLPonOptimal x → M.IsVWHC x ε ε' →
        admissible M.toInstance (programPolicy O P (lpReals x ++ [ε, ε']) M) ∧
        M.gain (programPolicy O P (lpReals x ++ [ε, ε']) M) ≥
          (((1 - f ε) * (1 - 1 / Real.exp 1 + ζ) : ℝ) : EReal) * M.optOn := by sorry

end StationaryBipMatching
