-- Prove2me | Theorems.hex_7a.hex_d4.Thm_FermiLindbladLearn_proposition_6_3
-- name    : FermiLindbladLearn.proposition_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:15:47.825926+00:00
-- url     : https://prove2.me/theorems/7ad4d602-1bd2-5b92-86d6-1212ecc9a001
-- title:
--   Proposition 6.3 — pair-block operations realize local internal block frames with $\kappa=\kappa_k=\mathcal O_k(1)$
-- statement:
--   There is $\kappa_k<\infty$ depending only on $k$ such that, for every learning region $S$ (nonempty, $|S|\le k$) with three distinct single-mode marker cores outside $S$ carrying marker Majoranas $\eta_i$, the pair-block scheme on $W(S)=S\cup X_1\cup X_2\cup X_3$ — input and output pairings of $W(S)$ drawn independently and uniformly (one unpaired mode, prepared in a parity eigenstate $(1+\sigma Z_j)/2$ and measured in $Z_j$, when $|W(S)|$ is odd), uniform even axes and signs $(1+S_bR_b)/4$ on input pairs and uniform even axes measured on output pairs, maximally mixed input and no measurement outside $W(S)$ — is a local internal block frame (Definition 6.2) for the curves (66)–(67) with $\kappa=\kappa_k$, uniformly over $\mathcal L\in\mathbb L_k$, queried curves and times $t\ge0$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: input and output pairings drawn independently and uniformly, then uniform axes and signs → seeds uniform on `shotSeeds (nearPairings W ×ˢ nearPairings W)`; reason: every near-pairing of $W$ has the same numbers of two-mode and one-mode blocks, hence the same number of axis-and-sign configurations, so the uniform law on seeds is the uniform pairing law followed by uniform axes and signs
--   - reading: the frame supplies unbiased estimators $Z_q$ from common data → estimators fixed as functions of the records, before the generator and the time; reason: an estimator computed from data cannot depend on the unknown generator
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Proposition 6.3, p. 20

import Mathlib
import Definitions.hex_9b.hex_29.Def_FermiLindbladLearn_Shadow

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Proposition 6.3 (Pair-block realization of local block frames), arXiv:2610.00448v1, p. 20.
There is `κ_k < ∞` depending only on `k` such that for every learning region `S` (nonempty,
`|S| ≤ k`) and marker Majoranas `η_i = γ_{a_i}` on three distinct marker modes outside `S`
(`W(S) = S ∪ X₁ ∪ X₂ ∪ X₃`), the pair-block scheme — input and output pairings of `W(S)` drawn
independently and uniformly (with one unpaired mode, prepared in a parity eigenstate
`(1 + σZ_j)/2` and measured in `Z_j`, when `|W(S)|` is odd), uniform even axes and signs
`(1 + S_b R_b)/4` on pairs and uniform even axes measured on output pairs, maximally mixed input
and no measurement outside `W(S)` — is a local internal block frame (Definition 6.2) for the
curves (66)–(67) with `κ = κ_k`, uniformly over all `L ∈ L_k`, curves and times `t ≥ 0`. -/
theorem proposition_6_3 (k : ℕ) (hk : 1 ≤ k) :
    ∃ κ : ℝ, ∀ (m : ℕ) (S : Finset (Fin m)) (a : Fin 3 → Fin (2 * m)),
      S.Nonempty → S.card ≤ k → Function.Injective (fun i => modeOf (a i)) →
      (∀ i, modeOf (a i) ∉ S) →
      IsBlockFrame (S ∪ Finset.univ.image (fun i => modeOf (a i)))
        (shotSeeds ((nearPairings (S ∪ Finset.univ.image (fun i => modeOf (a i)))) ×ˢ
          (nearPairings (S ∪ Finset.univ.image (fun i => modeOf (a i))))))
        shotSet (InLk k) (frameQueries S) (frameCurve a) κ := by sorry

end FermiLindbladLearn
