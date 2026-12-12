-- Prove2me | Theorems.hex_9e.hex_10.Thm_RandAKR_lemma_4
-- name    : RandAKR.lemma_4
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:19:17.654958+00:00
-- url     : https://prove2.me/theorems/9e10d11e-7997-59b7-b864-7d7c44907aac
-- title:
--   Lemma 4 — restrictions, duality and relabelling do not increase $R_{1/3}$
-- statement:
--   Let $h:2^\Omega\to\{0,1\}$ be a Boolean function on a finite coordinate set $\Omega$.
--
--   1. (Fixing coordinates.) For disjoint $\Lambda,\Gamma\subseteq\Omega$, the restriction $h_{\Lambda,\Gamma}(X)=h(\Gamma\cup X)$, $X\subseteq\Lambda$, satisfies
--   $$R_{1/3}(h_{\Lambda,\Gamma})\le R_{1/3}(h).$$
--   2. (Duality.) For $h^*(X)=1-h(\Omega\setminus X)$,
--   $$R_{1/3}(h^*)=R_{1/3}(h).$$
--   3. (Relabelling.) If $e:\Omega\to\Omega'$ is a bijection, then the function $X'\mapsto h(e^{-1}(X'))$ on $2^{\Omega'}$ has the same complexity as $h$.
--
--   These facts let every restriction, on either sign, inherit the query budget of the original property.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 4, Lemma 4

import Mathlib
import Definitions.hex_67.hex_22.Def_RandAKR_Query
import Definitions.hex_69.hex_c8.Def_RandAKR_Restriction

namespace RandAKR
theorem lemma_4 {Ω : Type} [Finite Ω] (h : Set Ω → Bool) :
    (∀ Λ Γ : Set Ω, Disjoint Λ Γ → R (restrictFn h Λ Γ) ≤ R h) ∧
      R (dual h) = R h ∧
      ∀ (Ω' : Type) (e : Ω ≃ Ω'), R (fun X : Set Ω' => h (e ⁻¹' X)) = R h := by sorry
end RandAKR
