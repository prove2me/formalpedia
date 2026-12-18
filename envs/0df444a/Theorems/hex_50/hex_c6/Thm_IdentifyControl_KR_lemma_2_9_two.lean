-- Prove2me | Theorems.hex_50.hex_c6.Thm_IdentifyControl_KR_lemma_2_9_two
-- name    : IdentifyControl.KR.lemma_2_9_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:50:40.909743+00:00
-- url     : https://prove2.me/theorems/50c60cca-fe18-5011-ba15-979a351dce42
-- title:
--   Khot–Regev Lemma 2.9 ($k=2$): $\mu_{1/2-\varepsilon}(\mathcal H)\ge\frac12$ forces two disjoint members
-- statement:
--   This is Lemma 2.9 of Khot and Regev for $k=2$.
--
--   Let $0<\varepsilon<\frac12$ and $p=\frac12-\varepsilon$. There is $n_0$ such that for every finite set $S$ with $|S|\ge n_0$ and every family $\mathcal H$ with
--
--   $$
--   \mu^S_p(\mathcal H)\ge\frac12,
--   $$
--
--   there are $H_1,H_2\in\mathcal H$ with $H_1,H_2\subseteq S$ and $H_1\cap H_2=\emptyset$.
--
--   In other words, an intersecting family of subsets of a large universe has $p$-biased measure below $\frac12$ when $p<\frac12$. The source derives the general case from Frankl's theorem; for $k=2$ this is the Erdős–Ko–Rado theorem. In the proof of Lemma 4.1 it produces the two disjoint sets that form an edge inside the supposed independent set.
--
--   **Formalization Note** The universe $S$ is a finite subset of an arbitrary type, and the members $H_1$, $H_2$ may coincide (both equal to $\emptyset$).
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 2.2.3, Lemma 2.9 (p. 7), case k = 2

import Mathlib
import Definitions.hex_1b.hex_04.Def_IdentifyControl_KRBiased

set_option autoImplicit false

namespace IdentifyControl.KR

theorem lemma_2_9_two (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ n₀ : ℕ, ∀ {α : Type} [DecidableEq α] (S : Finset α), n₀ ≤ S.card →
      ∀ 𝓗 : Finset (Finset α), 1 / 2 ≤ muS (1 / 2 - ε) S 𝓗 →
        ∃ H₁ ∈ 𝓗, ∃ H₂ ∈ 𝓗, H₁ ⊆ S ∧ H₂ ⊆ S ∧ Disjoint H₁ H₂ := by sorry

end IdentifyControl.KR
