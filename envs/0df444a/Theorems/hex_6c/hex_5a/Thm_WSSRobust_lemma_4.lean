-- Prove2me | Theorems.hex_6c.hex_5a.Thm_WSSRobust_lemma_4
-- name    : WSSRobust.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:40.893025+00:00
-- url     : https://prove2.me/theorems/6c5ac778-a614-51e3-bd0d-f0c059b4d9b2
-- title:
--   Lemma 4 (noiseless expected error): $\eta(n,d)=O(d/\sqrt n)$
-- statement:
--   Let $\eta(n,d)=\sup_\varsigma\mathbb E^{\varsigma^{\otimes n}}_{\rm meas}[\tfrac12\|\lambda/n-\operatorname{spec}(\varsigma)\|_1]$, the supremum over all states $\varsigma$ on $\mathbb C^d$ (eq. (10)). There is an absolute constant $C>0$ such that $\eta(n,d)\le C\,d/\sqrt n$ for all $n\ge1$ and all $d$.
--
--   Differences from the source:
--   - reading: η(n, d) = O(d/√n) → one existential absolute constant, quantified before n, d and every other variable; reason: the paper's O(·) is uniform in n and d; an absolute constant is its strongest reading
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Lemma 4, p. 9

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Lemma 4 (Noiseless expected error), arXiv:2610.03582v3, p. 9, eq. (10). With
`η(n, d) = sup_ς E^{ς^{⊗n}}_meas[½‖λ/n − spec ς‖₁]` (`WSSRobust.eta`), `η(n, d) = O(d/√n)`:
there is an absolute constant `C > 0` with `η(n, d) ≤ C d / √n` for all `n ≥ 1` and all `d`. -/
theorem lemma_4 :
    ∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ, 1 ≤ n → eta n d ≤ C * d / Real.sqrt n := by sorry

end WSSRobust
