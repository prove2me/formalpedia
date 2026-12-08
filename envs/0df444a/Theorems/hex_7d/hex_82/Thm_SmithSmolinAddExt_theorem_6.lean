-- Prove2me | Theorems.hex_7d.hex_82.Thm_SmithSmolinAddExt_theorem_6
-- name    : SmithSmolinAddExt.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:16.300475+00:00
-- url     : https://prove2.me/theorems/7d821632-cff9-5676-8cad-369a6562940b
-- title:
--   Theorem 6: $Q(\mathcal N_p)\le\mathrm{co}[\Delta(p),1-4p]$ for the depolarizing channel (corrected: $p\in[0,1/4]$)
-- statement:
--   For every $p\in[0,1/4]$, the quantum capacity of the depolarizing channel $\mathcal N_p(\rho)=(1-p)\rho+\frac p3(X\rho X+Y\rho Y+Z\rho Z)$ satisfies
--   $$Q(\mathcal N_p)\le\mathrm{co}\big[\Delta,\;1-4p\big](p),\qquad\Delta(p)=\min_{\cos^2(u/2)\cos^2(v/2)=1-p}H\big(\tfrac12[1+\sin u\sin v]\big)-H\big(\tfrac12[1+\cos u\cos v]\big),$$
--   the minimum over all real $(u,v)$, $H$ the binary entropy in bits, and $\mathrm{co}[f_1,f_2]$ the maximal convex function on $[0,1/4]$ that is $\le f_1$ and $\le f_2$.
--
--   Differences from the source:
--   - correction: Q(N_p) ≤ co[…](p) with no range for p, co over an unspecified domain → p ∈ [0, 1/4] and co the greatest convex minorant on [0, 1/4]; reason: for p > 1/4 the right side is ≤ 1 − 4p < 0 ≤ Q(N_p), so the printed inequality is false there (counterexample p = 1/2: right side ≤ −1); Fig. 1 plots p ∈ [0, 0.25] and the proof's endpoint is Q(N_{1/4}) = 0 (PDF pp. 3-5); the minorant over a larger interval is no larger, so [0, 1/4] is the strongest reading
--   - encoding: Q(N) = lim_n (1/n) max_φ I_c(N^{⊗n}, φ) (Eq. (1)) → Qcap N = sup_{n ≥ 1} (1/n) Q^(1)(N^{⊗n}); reason: Q^(1)(N^{⊗n}) is superadditive (product inputs) and at most n log₂|B|, so by Fekete's lemma the limit exists and equals the supremum; no default value is involved
--   - encoding: Q^(1)(N) = max_φ I_c(N, φ), I_c defined through a purification (Eqs. (2), (5)) → Q1 N = supremum over density operators φ of S(N(φ)) − S(N̂(φ)), N̂ the complementary channel of the canonical isometric extension, S in bits; reason: for a purification of φ, S(AB) of the output equals S(N̂(φ)) and S(B) = S(N(φ)) (the paper's own form in Eqs. (17), (34)); any isometric extension gives the same entropies; the maximum is attained by compactness
--   - encoding: co[f₁, …, fₙ], the maximal convex function ≤ every fᵢ → convexMinorant D f x = sSup {g x | g convex on D, g ≤ fᵢ on D for all i}; reason: the pointwise supremum of convex minorants is convex and ≤ every fᵢ, hence the maximal one; on [0, 1/4] the set is nonempty (the constant −1 is a minorant) and bounded above by fᵢ(x)
--   - encoding: Δ(p) = min over (u, v) → Delta p = sInf of the same set of values; reason: for p ∈ [0, 1/4] the constraint set is nonempty and compact modulo 2π and the objective is continuous with values in [−1, 1], so the infimum is the attained minimum
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Theorem 6, PDF p. 3

import Mathlib
import Definitions.hex_d0.hex_80.Def_SmithSmolinAddExt_Capacities
import Definitions.hex_39.hex_93.Def_SmithSmolinAddExt_Qubit
import Definitions.hex_24.hex_37.Def_SmithSmolinAddExt_Bounds

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Theorem 6, PDF p. 3.
-/

namespace SmithSmolinAddExt

open WildeQIT

/-- **Theorem 6** (arXiv:0712.2471v1, PDF p. 3, Eq. (23), domain corrected): "The capacity of the
depolarizing channel with error probability `p` satisfies `Q(N_p) ≤ co[Δ(p), 1 − 4p]`, where
`Δ(p) = min H(½[1 + sin u sin v]) − H(½[1 + cos u cos v])`, with the minimization over `(u, v)` such
that `cos²(u/2) cos²(v/2) = 1 − p`, and `co[f₁(p), …, fₙ(p)]` denotes the maximal convex function
that is less than or equal to all `fᵢ(p)`." For `p ∈ [0, 1/4]`, `co` taken over `[0, 1/4]`
(for `p > 1/4` the right side is `≤ 1 − 4p < 0 ≤ Q(N_p)`). -/
theorem theorem_6 (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp4 : p ≤ 1 / 4) :
    Qcap (depolarizing p hp) ≤
      convexMinorant (Set.Icc 0 (1 / 4)) ![Delta, fun t => 1 - 4 * t] p := by sorry

end SmithSmolinAddExt
