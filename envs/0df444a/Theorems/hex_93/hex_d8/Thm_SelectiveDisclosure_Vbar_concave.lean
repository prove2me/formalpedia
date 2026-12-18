-- Prove2me | Theorems.hex_93.hex_d8.Thm_SelectiveDisclosure_Vbar_concave
-- name    : SelectiveDisclosure.Vbar_concave
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:54:16.743663+00:00
-- url     : https://prove2.me/theorems/93d83de1-a215-598b-af0e-b14d33b3f9da
-- title:
--   The commitment value is concave in the prior
-- statement:
--   Fix finite sets of states $\Theta$ and actions $A$ and payoffs $u^s,u^r$. For a full-support prior $\pi$ write $\overline V(\pi)$ for the commitment value of the persuasion problem $(\Theta,A,\pi,u^s,u^r)$. Let $(\pi_i)_{i\in I}$ be finitely many full-support priors and $(w_i)_{i\in I}$ weights with $w_i\ge0$ and $\sum_i w_i=1$, and suppose
--
--   $$
--   \pi_0=\sum_{i\in I}w_i\,\pi_i .
--   $$
--
--   Then
--
--   $$
--   \sum_{i\in I}w_i\,\overline V(\pi_i)\;\le\;\overline V(\pi_0).
--   $$
--
--   In other words, $\overline V$ is concave in the prior; it is the concavification of $\bar u$. In the source's arguments this is the splitting step. An interim belief arising after a first experiment can be split further, so the sender's expected continuation value, averaged over the first experiment's posteriors, never exceeds the commitment value at the prior. It bounds the gains from deviations to other initial experiments.
--
--   **Formalization Note.** The priors are encoded as environments $E_i$ with the same payoffs `us`, `ur` as $E$ (hypotheses `hus`, `hur`), and the mixture condition is stated coordinatewise on `π0`.
-- source:
--   arXiv:2601.05914v1 (Bayesian Persuasion with Selective Disclosure), Section 3, eq. (1) (p. 8): V-bar as the concavification of u-bar; cf. Kamenica-Gentzkow (2011), Corollary 2

import Mathlib
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

namespace SelectiveDisclosure

theorem Vbar_concave {Θ A ι : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    [Fintype ι] (E : Environment Θ A) (Ei : ι → Environment Θ A)
    (hus : ∀ i, (Ei i).us = E.us) (hur : ∀ i, (Ei i).ur = E.ur)
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hmix : ∀ θ, ∑ i, w i * (Ei i).π0 θ = E.π0 θ) :
    ∑ i, w i * (Ei i).Vbar ≤ E.Vbar := by sorry

end SelectiveDisclosure
