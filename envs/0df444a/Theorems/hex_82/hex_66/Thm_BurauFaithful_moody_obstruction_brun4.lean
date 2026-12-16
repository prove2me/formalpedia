-- Prove2me | Theorems.hex_82.hex_66.Thm_BurauFaithful_moody_obstruction_brun4
-- name    : BurauFaithful.moody_obstruction_brun4
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:27:39.007122+00:00
-- url     : https://prove2.me/theorems/8266450e-84fe-55b2-babf-7fa79f9adba1
-- title:
--   Moody obstruction for nontrivial Brunnian 4-braids after adding a strand (Corollary 6.8 form)
-- statement:
--   Let $\Phi\in\mathrm{Brun}_4$ be a nontrivial Brunnian braid. Let $f:B_4\hookrightarrow B_5$ be the standard inclusion, which adds an unbraided fifth strand. Then there are a braid $y\in B_4$ and a braid $\Gamma\in B_5$ such that
--
--   $$\mathbb M_{f(y\Phi y^{-1})\cdot\Gamma}\;\neq\;\mathbb M_{\Gamma}.$$
--
--   Here $\mathrm{Brun}_4=K_1\cap K_2\cap K_3\cap K_4$ is as in [the Brun₄ definition](p2m:definition/123a031d-7081-5633-a372-0e4dc4c53675), and $\mathbb M$ is the [homological Moody polynomial](p2m:definition/af687921-a3bb-5a17-932e-78016b82f3a1) on five strands.
--
--   This is the topological heart of the proof of Theorem 6.9 of Bharathram–Birman–Brendle. Since $\Phi$ is pseudo-Anosov (Whittlesey), $\iota(\alpha,(\beta^*_3)\Phi)>0$. After conjugation by some $y$, $\Phi$ is a *proper product* $\Phi'\cdot\Gamma_1$ in $K_4$ (proof of Theorem 6.9, Figure 6.13). Corollary 6.8 then provides a push-map $\Gamma\in K_5$ with the displayed inequality; its proof goes through Proposition 6.7, the parity condition and Lemma 4.2.
--
--   Combined with Moody's criterion (Theorem 2.3) and Observation 2.1, this yields faithfulness of $\rho_4$ on $\mathrm{Brun}_4$.
--
--   **Formalization Note** The paper's $\Gamma$ lies in the point-pushing subgroup $K_5$; only its existence in $B_5$ is needed here. Products are read left to right, as in the paper.
-- source:
--   V. Bharathram, J. S. Birman, T. E. Brendle, The Burau representation of the braid group is faithful for n = 4, arXiv:2607.05283v2 (14 Sep 2026), Section 6.3, Corollary 6.8 (p. 24), applied as in the proof of Theorem 6.9 (Section 6.4, pp. 24-25)

import Definitions.hex_af.hex_68.Def_BurauFaithful_MoodyPolynomial
import Definitions.hex_54.hex_49.Def_BurauFaithful_StandardInclusion
import Definitions.hex_12.hex_3a.Def_BurauFaithful_Brunnian4
set_option autoImplicit false

namespace BurauFaithful

theorem moody_obstruction_brun4 (Φ : BraidsLinksMCG.ArtinBraidGroup 4) (hΦ : Φ ∈ brun4)
    (hne : Φ ≠ 1) :
    ∃ (y : BraidsLinksMCG.ArtinBraidGroup 4) (Γ : BraidsLinksMCG.ArtinBraidGroup 5),
      moodyPoly 2 (standardInclusion 4 (y * Φ * y⁻¹) * Γ) ≠ moodyPoly 2 Γ := by sorry

end BurauFaithful
