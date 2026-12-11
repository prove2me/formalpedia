-- Prove2me | Theorems.hex_54.hex_bc.Thm_FredholmBanach_exists_nhds_isClosed_interior_eq_empty_of_index_neg
-- name    : FredholmBanach.exists_nhds_isClosed_interior_eq_empty_of_index_neg
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T21:35:27.457758+00:00
-- url     : https://prove2.me/theorems/54bc838d-84a3-5698-95c2-6b28d8c264b7
-- title:
--   Local Sard–Smale for negative index: zero parameters near a regular zero lie in a closed set with empty interior
-- statement:
--   Let $\Lambda$, $E$, $Z$ be real Banach spaces, $U \subseteq \Lambda \times E$ open and $F : \Lambda \times E \to Z$ of class $C^1$ on $U$. Let $q \in U$ be a zero of $F$ such that $DF(q)$ is onto and the partial derivative $D_xF(q) : E \to Z$ is a Fredholm operator of negative index. Then $q$ has a neighbourhood $W$ and there is a closed set $T \subseteq \Lambda$ with empty interior such that $p \in T$ for every zero $(p, x) \in W \cap U$ of $F$.
--
--   This is the local form of the Sard–Smale theorem for negative index: around each regular zero, the set of parameters $p$ for which $F(p,\cdot)$ has a nearby zero is nowhere dense. Together with a countable cover of the zero set it yields the global meagreness statement.
--
--   **Formalization Note.** Fredholm is Mathlib's `ContinuousLinearMap.IsFredholm`; the index is `FredholmBanach.index u = finrank (ker u) − finrank (Z ⧸ range u)` from `Definitions/Def_FredholmBanach_Setting`. The partial derivative is written `(fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)`. No separability is assumed.
-- source:
--   S. Smale, An infinite dimensional version of Sard's theorem, Amer. J. Math. 87 (1965), Thm 1.3 (local form, negative index); used in H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III, Thm 1.15

import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.Basic

namespace FredholmBanach

open Topology

/-- Local form of the Sard–Smale statement for negative index. Let `Λ`, `E`, `Z` be real Banach
spaces, `U ⊆ Λ × E` open and `F : Λ × E → Z` of class `C¹` on `U`. Let `q ∈ U` be a zero of `F` at
which `DF(q)` is onto and the partial derivative `D_x F(q) : E → Z` is Fredholm of negative index.
Then `q` has a neighbourhood `W` such that the parameters `p` of all zeros `(p, x) ∈ W ∩ U` of `F`
lie in a closed subset of `Λ` with empty interior. -/
theorem exists_nhds_isClosed_interior_eq_empty_of_index_neg
    {Λ E Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (U : Set (Λ × E)) (hU : IsOpen U) (F : Λ × E → Z) (hF : ContDiffOn ℝ 1 F U)
    (q : Λ × E) (hqU : q ∈ U) (hq : F q = 0)
    (hrange : (fderiv ℝ F q).range = ⊤)
    (hfred : ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm)
    (hind : index ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0) :
    ∃ W ∈ 𝓝 q, ∃ T : Set Λ, IsClosed T ∧ interior T = ∅ ∧
      ∀ w ∈ W, w ∈ U → F w = 0 → w.1 ∈ T := by
  sorry

end FredholmBanach
