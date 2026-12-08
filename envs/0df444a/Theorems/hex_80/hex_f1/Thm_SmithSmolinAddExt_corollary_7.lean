-- Prove2me | Theorems.hex_80.hex_f1.Thm_SmithSmolinAddExt_corollary_7
-- name    : SmithSmolinAddExt.corollary_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:19.119117+00:00
-- url     : https://prove2.me/theorems/80f1843d-2fdf-5736-8e84-3405c118c709
-- title:
--   Corollary 7: $Q(\mathcal N_p)\le\mathrm{co}[1-H(p),H(\frac{1-\gamma(p)}2)-H(\frac{\gamma(p)}2),1-4p]$ (corrected: $p\in[0,1/4]$)
-- statement:
--   For every $p\in[0,1/4]$,
--   $$Q(\mathcal N_p)\le\mathrm{co}\Big[1-H(p),\;H\Big(\frac{1-\gamma(p)}2\Big)-H\Big(\frac{\gamma(p)}2\Big),\;1-4p\Big](p),\qquad\gamma(p)=4\sqrt{1-p}\,(1-\sqrt{1-p}),$$
--   where $\mathcal N_p$ is the depolarizing channel, $H$ the binary entropy in bits and $\mathrm{co}$ the greatest convex minorant on $[0,1/4]$.
--
--   Differences from the source:
--   - correction: Q(N_p) ≤ co[…](p) with no range for p, co over an unspecified domain → p ∈ [0, 1/4] and co the greatest convex minorant on [0, 1/4]; reason: for p > 1/4 the right side is ≤ 1 − 4p < 0 ≤ Q(N_p), so the printed inequality is false there (counterexample p = 1/2: right side ≤ −1); Fig. 1 plots p ∈ [0, 0.25] and the proof's endpoint is Q(N_{1/4}) = 0 (PDF pp. 3-5); the minorant over a larger interval is no larger, so [0, 1/4] is the strongest reading
--   - encoding: Q(N) = lim_n (1/n) max_φ I_c(N^{⊗n}, φ) (Eq. (1)) → Qcap N = sup_{n ≥ 1} (1/n) Q^(1)(N^{⊗n}); reason: Q^(1)(N^{⊗n}) is superadditive (product inputs) and at most n log₂|B|, so by Fekete's lemma the limit exists and equals the supremum; no default value is involved
--   - encoding: Q^(1)(N) = max_φ I_c(N, φ), I_c defined through a purification (Eqs. (2), (5)) → Q1 N = supremum over density operators φ of S(N(φ)) − S(N̂(φ)), N̂ the complementary channel of the canonical isometric extension, S in bits; reason: for a purification of φ, S(AB) of the output equals S(N̂(φ)) and S(B) = S(N(φ)) (the paper's own form in Eqs. (17), (34)); any isometric extension gives the same entropies; the maximum is attained by compactness
--   - encoding: co[f₁, …, fₙ], the maximal convex function ≤ every fᵢ → convexMinorant D f x = sSup {g x | g convex on D, g ≤ fᵢ on D for all i}; reason: the pointwise supremum of convex minorants is convex and ≤ every fᵢ, hence the maximal one; on [0, 1/4] the set is nonempty (the constant −1 is a minorant) and bounded above by fᵢ(x)
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Corollary 7, PDF p. 3

import Mathlib
import Definitions.hex_d0.hex_80.Def_SmithSmolinAddExt_Capacities
import Definitions.hex_39.hex_93.Def_SmithSmolinAddExt_Qubit
import Definitions.hex_24.hex_37.Def_SmithSmolinAddExt_Bounds

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Corollary 7, PDF p. 3.
-/

namespace SmithSmolinAddExt

open WildeQIT

/-- **Corollary 7** (arXiv:0712.2471v1, PDF p. 3, domain corrected):
"`Q(N_p) ≤ co[1 − H(p), H((1 − γ(p))/2) − H(γ(p)/2), 1 − 4p]`, where
`γ(p) = 4√(1 − p)(1 − √(1 − p))`." For `p ∈ [0, 1/4]`, `co` the greatest convex minorant over
`[0, 1/4]`. -/
theorem corollary_7 (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp4 : p ≤ 1 / 4) :
    Qcap (depolarizing p hp) ≤
      convexMinorant (Set.Icc 0 (1 / 4))
        ![fun t => 1 - WildeQIT.binaryEntropy t,
          fun t => WildeQIT.binaryEntropy ((1 - gammaDep t) / 2) -
            WildeQIT.binaryEntropy (gammaDep t / 2),
          fun t => 1 - 4 * t] p := by sorry

end SmithSmolinAddExt
