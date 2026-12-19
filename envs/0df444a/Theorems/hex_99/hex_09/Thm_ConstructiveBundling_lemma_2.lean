-- Prove2me | Theorems.hex_99.hex_09.Thm_ConstructiveBundling_lemma_2
-- name    : ConstructiveBundling.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:03:09.533542+00:00
-- url     : https://prove2.me/theorems/990956b9-48bd-5b15-b5e4-a373a2ad8ee9
-- title:
--   Lemma 2 — the chord test (2)
-- statement:
--   Suppose Assumption 2 holds. For $b, b', b''$ with $\varphi(b,\underline t) < \varphi(b',\underline t) < \varphi(b'',\underline t)$ and $\varphi(b,\overline t) > \varphi(b',\overline t) > \varphi(b'',\overline t)$, $b'$ is very weakly dominated by a convex combination of $b$ and $b''$ if and only if
--   $$\frac{\varphi(b,\overline t) - \varphi(b',\overline t)}{\varphi(b',\overline t) - \varphi(b'',\overline t)} \ge \frac{\varphi(b,\underline t) - \varphi(b',\underline t)}{\varphi(b',\underline t) - \varphi(b'',\underline t)}. \qquad (2)$$
--   The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Lemma 2, p. 11, PDF p. 13

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_c8.hex_a1.Def_ConstructiveBundling_Dominance

namespace ConstructiveBundling

/-- **Lemma 2** (arXiv:2502.07863v4, Lemma 2, p. 11). Suppose Assumption 2 holds. For any
`b, b′, b′′ ∈ B` with `ϕ(b, t̲) < ϕ(b′, t̲) < ϕ(b′′, t̲)` and `ϕ(b, t̄) > ϕ(b′, t̄) > ϕ(b′′, t̄)`, `b′` is very
weakly dominated by a convex combination of `b` and `b′′` if and only if
`(ϕ(b, t̄) − ϕ(b′, t̄)) / (ϕ(b′, t̄) − ϕ(b′′, t̄)) ≥ (ϕ(b, t̲) − ϕ(b′, t̲)) / (ϕ(b′, t̲) − ϕ(b′′, t̲))` (2).
The standing assumptions of Section 2 are in force. -/
theorem lemma_2 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (b b' b'' : Bundle n)
    (hlo1 : virtualValue tlo thi f v b tlo < virtualValue tlo thi f v b' tlo)
    (hlo2 : virtualValue tlo thi f v b' tlo < virtualValue tlo thi f v b'' tlo)
    (hhi1 : virtualValue tlo thi f v b' thi < virtualValue tlo thi f v b thi)
    (hhi2 : virtualValue tlo thi f v b'' thi < virtualValue tlo thi f v b' thi) :
    VeryWeaklyDominatedBy tlo thi f v {b, b''} (pointMass b') ↔
      (virtualValue tlo thi f v b tlo - virtualValue tlo thi f v b' tlo) /
          (virtualValue tlo thi f v b' tlo - virtualValue tlo thi f v b'' tlo) ≤
        (virtualValue tlo thi f v b thi - virtualValue tlo thi f v b' thi) /
          (virtualValue tlo thi f v b' thi - virtualValue tlo thi f v b'' thi) := by sorry

end ConstructiveBundling
