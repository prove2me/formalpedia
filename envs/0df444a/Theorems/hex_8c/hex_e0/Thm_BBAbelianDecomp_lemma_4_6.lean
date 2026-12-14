-- Prove2me | Theorems.hex_8c.hex_e0.Thm_BBAbelianDecomp_lemma_4_6
-- name    : BBAbelianDecomp.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:59.783309+00:00
-- url     : https://prove2.me/theorems/8ce0d069-7f75-52c0-8886-53c79419c624
-- title:
--   Lemma 4.6 — random-subset sampling vs. uniform sampling: $\mathrm{TV}=O(d^2/X)$
-- statement:
--   Let $G$ be a finite Abelian group of order $N$ and let $n=\lceil\log_2N\rceil$. Choose $\mathcal X$ uniformly among the subsets of $G$ of size $X=\lceil n^{500\sqrt n}\rceil$, and then form $S_1$ by sampling $d$ elements independently and uniformly from $\mathcal X$. Let $S_2$ be $d$ independent uniform samples from $G$. The laws $\mu_1,\mu_2$ of $S_1,S_2$ satisfy
--   $$\mathrm{TV}(\mu_1,\mu_2)=O(d^2/X),$$
--   where the implied constant is absolute.
--
--   The lemma transfers failure bounds between the random-subset experiment used in the short-basis proof and direct uniform sampling.
--
--   Differences from the source:
--   - encoding: the experiment 'choose 𝒳 among the subsets of size X' → hypothesis X ≤ N; reason: without it there is no subset of size X and the experiment is undefined; the paper's setting (p. 20) takes n large enough that X < N/2, and its proof uses X ≤ N
--   - encoding: O(d²/X) → ∃ C absolute, chosen before G and d; reason: asymptotic notation with an absolute constant
--   - generalization: d = ⌈√n⌉ + ⌈c log₂ n⌉, the sampling length fixed on p. 20 → every d ≥ 0; reason: the proof (pp. 20–21) works for every d (the case d > X is the trivial bound TV ≤ 1), so the source's d is a special case
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Lemma 4.6, p. 20 (PDF 20)

import Mathlib
import Definitions.hex_b7.hex_96.Def_BBAbelianDecomp_Character

namespace BBAbelianDecomp

/-- arXiv:2609.36480v2, Lemma 4.6, p. 20 (PDF 20). Let `|G| = N`, `n = ⌈log₂ N⌉`,
`X = ⌈n^{500√n}⌉`. The law `μ₁` of `d` independent uniform samples from a uniformly random
`X`-subset `𝒳 ⊆ G` and the law `μ₂` of `d` independent uniform samples from `G` satisfy
`TV(μ₁, μ₂) = O(d²/X)`, with an absolute constant. (`X ≤ N` is required for the experiment to be
defined.) -/
theorem lemma_4_6 : ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (d : ℕ),
    Xparam (Nat.clog 2 (Fintype.card G)) ≤ Fintype.card G →
    tv (subsetSampleLaw (Xparam (Nat.clog 2 (Fintype.card G))) d) (unif (Fin d → G)) ≤
      C * (d : ℝ) ^ 2 / (Xparam (Nat.clog 2 (Fintype.card G)) : ℝ) := by sorry

end BBAbelianDecomp
