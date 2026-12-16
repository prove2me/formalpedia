-- Prove2me | Theorems.hex_98.hex_40.Thm_BurauFaithful_artin_right_action_exists
-- name    : BurauFaithful.artin_right_action_exists
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:05:51.842664+00:00
-- url     : https://prove2.me/theorems/984088df-b90f-5459-83da-a8f71eaef7fd
-- title:
--   Artin's automorphisms define a right action of $B_n$ on $F_n$
-- statement:
--   There is a right action of the braid group $B_n$ on the free group $F_n=\langle x_1,\dots,x_n\rangle$ by endomorphisms in which each generator $\sigma_i$ acts by Artin's automorphism
--   $$x_i\mapsto x_ix_{i+1}x_i^{-1},\qquad x_{i+1}\mapsto x_i,\qquad x_j\mapsto x_j\ (j\ne i,i+1).$$
--   Formally: there is a group homomorphism $R:B_n\to\operatorname{End}(F_n)^{\mathrm{op}}$ such that $R(\sigma_i)$ is Artin's endomorphism for every $i$. Here "right action" means $x\cdot(\Phi\Psi)=(x\cdot\Phi)\cdot\Psi$, which is the convention of the source, where braids act on arcs on the right.
--
--   This follows from the classical left representation $B_n\to\operatorname{Aut}(F_n)$ (Birman, Cor. 1.8.3) by composing with the anti-automorphism of $B_n$ that reverses words; the braid relations are palindromic, so that anti-automorphism exists. The statement is used to show that theorems quantifying over such right actions are not vacuous.
-- source:
--   Bharathram–Birman–Brendle, The Burau representation of B4 is faithful, arXiv:2607.05283v2, Section 2 (convention: braids act on the right); Birman, Braids, Links and Mapping Class Groups, Ch. 1, eq. (1-14) and Corollary 1.8.3.

import Mathlib
import Definitions.hex_e7.hex_67.Def_BraidsLinksMCG_ArtinBraidGroup
import Definitions.hex_d8.hex_29.Def_BraidsLinksMCG_ArtinEndo
open BraidsLinksMCG

namespace BurauFaithful

theorem artin_right_action_exists (n : ℕ) :
    ∃ R : ArtinBraidGroup n →* (Monoid.End (FreeGroup (Fin n)))ᵐᵒᵖ,
      ∀ i : Fin (n - 1), (R (sigma i)).unop = artinEndo n i := by sorry

end BurauFaithful
