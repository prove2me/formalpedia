-- Prove2me | Theorems.hex_54.hex_e1.Thm_BoundedRandDistortion_theorem_2_8_characterisation
-- name    : BoundedRandDistortion.theorem_2_8_characterisation
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:28.105507+00:00
-- url     : https://prove2.me/theorems/54e1257a-7a1f-5893-a23b-981de3cfdfdb
-- title:
--   Theorem 2.8 — biased-metric characterisation of distortion at most $1+2\lambda$
-- statement:
--   Let $\lambda\ge0$. In every election and for every lottery $D=(p_j)$: selecting from $D$ has metric distortion at most $1+2\lambda$ if and only if $\int_0^\infty\ell(D,t)\,dt\le\lambda\int_0^\infty r(t)\,dt$ for every vector $x\in\mathbb R^m_{\ge0}$ with $x_{i^*}=0$ (every choice of $i^*$). Applied to $D=f(\mathcal E)$ in every election this is the stated characterisation of a voting rule $f$.
--
--   Differences from the source:
--   - generalization: a voting rule f, the condition for every preference profile → one election and one lottery D at a time; reason: the per-election equivalence, applied to D = f(E) in every election E, gives exactly the printed rule statement
--   - reading: λ unrestricted → 0 ≤ λ; reason: distortion is at least 1 (Definition 2.4), so the bound 1 + 2λ is meant with λ ≥ 0
-- source:
--   arXiv:2602.08871v2, Theorem 2.8, p. 8 (PDF 10)

import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost
import Definitions.hex_87.hex_2d.Def_BoundedRandDistortion_BiasedVector

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Theorem 2.8 (PDF p. 10), stated election by election: for `λ ≥ 0`, selecting from the
lottery `D = (p_j)` has metric distortion at most `1 + 2λ` if and only if
`∫_0^∞ ℓ(D,t) dt ≤ λ ∫_0^∞ r(t) dt` for every vector `x ∈ ℝ^m_{≥0}` with `x_{i*} = 0`.
Applied to every election with `D = f(E)` this is the printed statement about a rule `f`. -/
theorem theorem_2_8_characterisation {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (D : C → ℝ) (hD : IsLottery D) (lam : ℝ) (hlam : 0 ≤ lam) :
    LotteryDistortionAtMost E D (1 + 2 * lam) ↔
      ∀ B : BiasedVector C, Lint E B D ≤ lam * Rint E B := by sorry

end BoundedRandDistortion
