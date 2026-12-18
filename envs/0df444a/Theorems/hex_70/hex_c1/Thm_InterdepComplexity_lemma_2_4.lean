-- Prove2me | Theorems.hex_70.hex_c1.Thm_InterdepComplexity_lemma_2_4
-- name    : InterdepComplexity.lemma_2_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:16:11.885986+00:00
-- url     : https://prove2.me/theorems/70c18760-07a6-5a0f-a560-4594b727c74e
-- title:
--   Lemma 2.4: $R_V(\rho,x)\le R_C(\rho,x)$, with equality for deterministic $x$
-- statement:
--   For every table of positive ratios $\rho$ and every allocation rule $x$, $R_V(\rho,x)\le R_C(\rho,x)$, and $R_V(\rho,x)=R_C(\rho,x)$ when $x$ is deterministic.
--
--   Differences from the source:
--   - generalization: ratios $\rho_i(s)\in(0,1]$ with maximum $1$ at each profile (eq. (ρ)) → any positive table $\rho$; reason: Jensen's inequality only needs $\rho>0$; the paper's ratios are a special case
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Lemma 2.4, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios

namespace InterdepComplexity

/-- **Lemma 2.4** (Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence,
arXiv:2603.18668v1, Lemma 2.4, p. 7 (PDF 8)). Given an allocation `x`,
`R_V(ρ, x) ≤ R_C(ρ, x)`, with equality if `x` is deterministic (the common value is `R(ρ, x)`).

**Formalization Note.** Stated for every allocation rule `x` (`x_i(s) ∈ [0,1]`, eq. (1)) and
every table of positive ratios `ρ`; the paper's ratios lie in `(0, 1]` with maximum `1` at each
profile, a special case. -/
theorem lemma_2_4 {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (hρ : ∀ i s, 0 < ρ i s)
    (x : AllocRule n k) (hx : IsAllocRule x) :
    ratioV ρ x ≤ ratioC ρ x ∧ (IsDeterministic x → ratioV ρ x = ratioC ρ x) := by sorry

end InterdepComplexity
