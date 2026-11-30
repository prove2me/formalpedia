-- Prove2me | Theorems.hex_a1.hex_44.Thm_MultiSpinCounting_Positive_machine_estimate
-- name    : MultiSpinCounting.Positive.machine_estimate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:43:48.884125+00:00
-- url     : https://prove2.me/theorems/a14460e3-a94b-5012-b348-283ea87f6c9c
-- title:
--   Theorem 1.4 — a bit machine computing the exact estimate $\widehat Z$
-- statement:
--   The bit-complexity part of the proof of Theorem 1.4 (pp. 17-18), stated for the exact estimate rather than its accuracy.
--
--   Fix an integer $q\ge3$, walk-growth constants $K\ge1$, $\alpha\ge0$, $D\ge1$, and natural constants $c_R,c_P$. Then there are a constant $C\ge1$ and one finite multi-stack bit machine $M$ with the following property. Let $\Phi$ be an instance on $n\ge1$ vertices (all active) with positive rational interactions and fields whose graph satisfies the self-avoiding-walk bound
--   $$
--   S_\ell(G)\le K n^{\alpha} D^{\ell}\qquad(\ell\ge0),
--   $$
--   and let $\varepsilon\in(0,1)$ be rational. With depth $R=c_R\,\mathrm{sizeParam}(n,\varepsilon)$ and precision $P=c_P\,\mathrm{sizeParam}(n,\varepsilon)+3$, let
--   $$
--   \widehat Z=w(0,\dots,0)\prod_{j=1}^{n}\Bigl(\min_{z\in\mathcal P_R(\Phi^{(j)},v_j)} z_0\Bigr)^{-1}
--   $$
--   be the estimate of the proof of Theorem 1.4 (all vertices pinned to the spin $0$). Then $\widehat Z$ is rational, and $M$, started on the binary encoding of $(\Phi,\varepsilon)$, halts with the binary encoding of $\widehat Z$ within
--   $$
--   \left(\frac{n+|\Phi|+\mathrm{bit}(\varepsilon)}{\varepsilon}\right)^{C}
--   $$
--   steps.
--
--   This isolates the computational content of Theorem 1.4: combined with the soundness of the polytopes, Corollary 4.4 and the self-reduction identity, it gives the deterministic approximation scheme.
--
--   **Formalization Note** The estimate is `zhatMath` of the definition `MultiSpinCounting_Positive_AlgTarget`; the machine model, encodings and step count are those of the main theorem (`BitMachine`, `Runs`, `encInstance`, `encRat`).
-- source:
--   Li and Yang, STOC 2027 submission #268, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/268.pdf, pp. 17-18, proof of Theorem 1.4 (bit complexity), with (4.6)

import Mathlib
import Definitions.hex_dc.hex_b8.Def_MultiSpinCounting_Positive_Encoding
import Definitions.hex_b2.hex_89.Def_MultiSpinCounting_Positive_AlgTarget

namespace MultiSpinCounting.Positive
open OnlineCRS.Combine

/-- The machine of the proof of Theorem 1.4 (pp. 17-18): for fixed `q`, walk-growth constants
`K, α, D` and depth/precision constants `c_R, c_P`, one bit machine outputs the exact rational
value of the estimate `zhatMath` within time polynomial in `(n + |Φ| + bit(ε))/ε`. -/
theorem machine_estimate (q : ℕ) (hq : 3 ≤ q) (K α D : ℝ) (hK : 1 ≤ K) (hα : 0 ≤ α)
    (hD : 1 ≤ D) (cR cP : ℕ) :
    ∃ (C : ℕ) (M : BitMachine), 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (Φ : Instance n q ℚ),
        Φ.active = Finset.univ → IsPositive Φ → WalkBound Φ n K α D →
        ∀ ε : ℚ, 0 < ε → ε < 1 →
        ∃ (Zhat : ℚ) (m : ℕ),
          (Zhat : ℝ) = zhatMath cR cP ⟨0, by omega⟩ Φ ε ∧
          (m : ℝ) ≤ (((n : ℝ) + (encInstance Φ).length + (encRat ε).length) / (ε : ℝ)) ^ C ∧
          Runs M (inputEncoding Φ ε) (encRat Zhat) m := by sorry

end MultiSpinCounting.Positive
