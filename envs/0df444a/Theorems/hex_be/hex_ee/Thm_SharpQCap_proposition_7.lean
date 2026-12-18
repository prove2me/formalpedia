-- Prove2me | Theorems.hex_be.hex_ee.Thm_SharpQCap_proposition_7
-- name    : SharpQCap.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:29.821819+00:00
-- url     : https://prove2.me/theorems/beeef0b3-3776-59ec-8089-1595eb5e316e
-- title:
--   Proposition 7 — exponential strong-converse rates pass to $\mathcal N=\mathcal R\circ\hat{\mathcal N}$
-- statement:
--   Let $\hat{\mathcal N}:A'\to\hat B$ and $\mathcal R:\hat B\to B$ be channels and $\mathcal N=\mathcal R\circ\hat{\mathcal N}$. Then every exponential strong-converse rate for $\hat{\mathcal N}$ is one for $\mathcal N$; in particular $Q_{\exp}^{(\dagger)}(\mathcal N)\le Q_{\exp}^{(\dagger)}(\hat{\mathcal N})$.
--
--   Differences from the source:
--   - encoding: N = R ∘ N̂ → a channel N with N(X) = R(N̂(X)) for every operator X; reason: the composite is given as a channel equal to R ∘ N̂ as a map; same instances
--   - encoding: capacities, lim inf and lim sup as extended real numbers → EReal sSup/sInf, lim inf/lim sup of the coerced real sequences; reason: Lean convention; same values, no junk value of a real sup/inf
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Proposition 7, p. 7

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Proposition 7, p. 7:
"Suppose `N = R ∘ N̂` for channels `N̂ : A′ → B̂` and `R : B̂ → B`. Then every exponential
strong-converse rate for `N̂` is one for `N`; in particular `Q_exp(†)(N) ≤ Q_exp(†)(N̂)`."
-/

namespace SharpQCap

open WildeQIT

/-- **Proposition 7** (receiver post-processing). `N = R ∘ N̂` is equality of maps on all
operators of `A′`. -/
theorem proposition_7 {A' Bh B : Type} [Fintype A'] [DecidableEq A'] [Fintype Bh]
    [DecidableEq Bh] [Fintype B] [DecidableEq B]
    (Nh : QChannel A' Bh) (R : QChannel Bh B) (N : QChannel A' B)
    (hN : ∀ X : Matrix A' A' ℂ, N.apply X = R.apply (Nh.apply X)) :
    (∀ r : ℝ, IsExpSCRate Nh r → IsExpSCRate N r) ∧ Qexp N ≤ Qexp Nh := by sorry

end SharpQCap
