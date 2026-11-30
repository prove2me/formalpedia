-- Prove2me | Theorems.hex_99.hex_3a.Thm_OnlineRealSampling_Exact_Aux_recycle_fibre
-- name    : OnlineRealSampling.Exact.Aux.recycle_fibre
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:57.303198+00:00
-- url     : https://prove2.me/theorems/993aa55f-5240-56cc-8a11-b7007b112c98
-- title:
--   Recycle on a fibre X = x
-- statement:
--   Let $F$ have a valid oracle, $1\le M\le\Delta$, $Z$ uniform on $\{0,\dots,M-1\}$ independent of the fair bits, and $x$ with $f(x)>0$. There are constants $s\in\mathbb N$ and integers $U^-,U^+$ (depending on $F,M,\Delta,x$ only) such that every halting call of $\mathrm{Sample}(F,(Z,M),\Delta)$ with output $X=x$ has
--
--   1. Recycle values $s$, $U^-$, $U^+$;
--   2. $T=\max\{r,s\}$ fresh bits, where $r=\max\{0,t-\lfloor\lg M\rfloor\}$ and $t$ is the final precision of IntervalSample;
--   3. recycled state $(Z',M')=(V-U^-,U^+-U^-)$ if $U^-\le V<U^+$, and $(0,1)$ otherwise.
--
--   Moreover, for every integer $v$ with $U^-\le v<U^+$,
--
--   $$\Pr[X=x,\ V=v]=\frac{1}{2^sM}.$$
--
--   This is the computation behind (29) and Proposition 5.4: the integer $V$ is uniform over the window $[U^-,U^+)$, which lies inside the image of $[F(x-1),F(x)]$.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Algorithm 3, Propositions 5.2 and 5.4, proof of Theorem 5.6 (29), pp. 9–11

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- On the fibre `X = x` (`f(x) > 0`) the Recycle quantities `s, U⁻, U⁺` are constants, the
number of fresh bits is `T = max{r, s}` with `r = max{0, t - ⌊lg M⌋}`, the recycled state is
`(V - U⁻, U⁺ - U⁻)` or `(0, 1)`, and `V` is uniform: each `v ∈ [U⁻, U⁺)` has probability
`1/(2^s M)` jointly with `X = x`. -/
theorem recycle_fibre (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (hM : 1 ≤ M)
    (hMΔ : M ≤ Δ) (x : ℕ) (hx : 0 < pmf O.F x) :
    ∃ (s : ℕ) (Um Up : ℤ),
      (∀ (p : ℕ × (ℕ → Bool)) (out : SampleOut), sampleOn w O.toOracleAccess M Δ p = some out →
        out.X = x →
          out.sv = s ∧ out.Um = Um ∧ out.Up = Up ∧ out.T = max out.r s ∧
          (out.r : ℤ) = max 0 ((out.tFinal : ℤ) - (Nat.log 2 M : ℤ)) ∧
          ((Um ≤ out.V ∧ out.V < Up ∧ (out.M' : ℤ) = Up - Um ∧ (out.Z' : ℤ) = out.V - Um) ∨
            (¬ (Um ≤ out.V ∧ out.V < Up) ∧ out.M' = 1 ∧ out.Z' = 0))) ∧
      ∀ v : ℤ, Um ≤ v → v < Up →
        stepMeasure M {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧ out.X = x ∧
            out.V = v} = ENNReal.ofReal (1 / (2 ^ s * M)) := by sorry
end OnlineRealSampling.Exact.Aux
