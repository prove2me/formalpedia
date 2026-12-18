-- Prove2me | Theorems.hex_92.hex_c7.Thm_ProperEqExtensive_T57_exists_nfProperEq
-- name    : ProperEqExtensive.T57.exists_nfProperEq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:24:58.143808+00:00
-- url     : https://prove2.me/theorems/92c7a3cb-ac98-5345-8aa4-fab20601c695
-- title:
--   Every extensive-form game has a normal-form proper equilibrium
-- statement:
--   Let $\Gamma$ be an $n$-player extensive-form game in sequence form, with sequence-form strategy polytopes $X_1,\dots,X_n$. Then $\Gamma$ has a normal-form proper equilibrium: there is a profile $x \in \prod_i X_i$ which is the sequence-form image of a proper equilibrium of the normal form of $\Gamma$ (Myerson's existence theorem).
--
--   By Theorem 4.2, normal-form proper equilibria coincide with sequentially proper equilibria, i.e. limit points of $\varepsilon$-sequentially proper equilibria as $\varepsilon \to 0^+$; these exist by Kakutani's fixed-point theorem applied to the best-response correspondence of program (4), which has nonempty values by Lemma 4.1. This existence statement is the totality part of every membership claim in Theorem 5.7.
-- source:
--   arXiv:2602.10096v1 (Brian Hu Zhang et al., The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4-5 (existence of proper equilibria, Myerson 1978; via Lemma 4.1 and Theorem 4.2, p. 10, PDF p. 12)

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem exists_nfProperEq (Γ : EFG) : ∃ x : Γ.Profile, Γ.IsNFProperEqPoint x := by sorry

end ProperEqExtensive.T57
