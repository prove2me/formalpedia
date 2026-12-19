-- Prove2me | Theorems.hex_a9.hex_ec.Thm_ProperEqExtensive_AppB_refinements_exist
-- name    : ProperEqExtensive.AppB.refinements_exist
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:30:25.371368+00:00
-- url     : https://prove2.me/theorems/a9ec7da6-c9eb-5ace-8ed3-6c20ed8bbaa5
-- title:
--   Proper, quasi-proper, quasi-perfect and Nash equilibria exist
-- statement:
--   Existence of the refinements in Figure 3 that this platform formalizes.
--
--   Every finite extensive-form game $\Gamma$ (with perfect recall, in sequence form) has a profile $x$ that is simultaneously
--   1. a normal-form proper equilibrium,
--   2. a quasi-proper equilibrium,
--   3. a quasi-perfect equilibrium, and
--   4. a Nash equilibrium. That is, each $x_i$ lies in player $i$'s sequence-form polytope $X_i$, and for every $y\in X_i$,
--   $$
--   \langle u_i(x_{-i}),\,y\rangle\le\langle u_i(x_{-i}),\,x_i\rangle,
--   $$
--   where $u_i(x_{-i})$ is player $i$'s utility vector against the others' strategies.
--
--   Appendix B of the source states: "All notions appearing in Figure 3 are guaranteed to exist". This theorem covers the four refinements of that figure that are formalized here, namely Nash, quasi-perfect, quasi-proper and normal-form proper equilibria, and it exhibits one profile satisfying all of them at once.
--
--   **Formalization Note** The notions are `EFG.IsNFProperEqPoint`, `EFG.IsQuasiProperEq` (platform definition `ProperEqExtensive_QuasiProper`) and `EFG.IsQuasiPerfectEq` (`ProperEqExtensive_QPE`). The Nash condition is stated through the sequence-form utility vector `EFG.uvec`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix B, p. 20 (PDF p. 22): Figure 3 and 'All notions appearing in Figure 3 are guaranteed to exist'.

import Mathlib
import Definitions.hex_40.hex_0e.Def_ProperEqExtensive_QuasiProper
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE

namespace ProperEqExtensive.AppB

open ProperEqExtensive

theorem refinements_exist (Γ : EFG) :
    ∃ x : Γ.Profile, Γ.IsNFProperEqPoint x ∧ Γ.IsQuasiProperEq x ∧ Γ.IsQuasiPerfectEq x ∧
      ∀ i, x i ∈ (Γ.T i).seqPoly ∧
        ∀ y ∈ (Γ.T i).seqPoly, ip (Γ.uvec i x) y ≤ ip (Γ.uvec i x) (x i) := by sorry

end ProperEqExtensive.AppB
