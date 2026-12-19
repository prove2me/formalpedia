-- Prove2me | Theorems.hex_64.hex_94.Thm_ProperEqExtensive_AppB_figure3_existence
-- name    : ProperEqExtensive.AppB.figure3_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:40:15.64148+00:00
-- url     : https://prove2.me/theorems/64943036-6b5f-58cf-b10a-6325db217337
-- title:
--   Appendix B: all Figure 3 refinements exist
-- statement:
--   Appendix B of the source states that all equilibrium notions in Figure 3 are guaranteed to exist. This theorem establishes that claim for every refinement formalized on the platform.
--
--   **Claim.** Every extensive-form game $\Gamma$ (with perfect recall, in sequence form) admits each of the following:
--
--   1. a normal-form proper equilibrium;
--   2. a quasi-proper equilibrium;
--   3. a quasi-perfect equilibrium;
--   4. an extensive-form (trembling-hand) perfect equilibrium; and
--   5. a Nash equilibrium: a profile $x$ in which each $x_i$ lies in player $i$'s sequence-form polytope $Q_i$ and maximizes $\langle u_i(x_{-i}),y\rangle$ over $y\in Q_i$.
--
--   A single normal-form proper equilibrium witnesses items 1, 2, 3 and 5, because of the refinement chain NF-proper $\Rightarrow$ quasi-proper $\Rightarrow$ quasi-perfect $\Rightarrow$ Nash shown by the arrows of Figure 3. Extensive-form perfect equilibria lie on a different branch of the diagram and exist by Selten's theorem. Since the refinements form chains, existence of the most refined notion gives existence of every coarser one.
--
--   **Formalization Note** Sequential and subgame-perfect equilibria are not formalized on the platform, so they are not included.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix B, Figure 3 and the paragraph below it (PDF p. 20).

import Mathlib
import Definitions.hex_40.hex_0e.Def_ProperEqExtensive_QuasiProper
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE
import Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE

namespace ProperEqExtensive.AppB

open ProperEqExtensive

theorem figure3_existence (Γ : EFG) :
    (∃ x : Γ.Profile, Γ.IsNFProperEqPoint x) ∧ (∃ x : Γ.Profile, Γ.IsQuasiProperEq x) ∧
      (∃ x : Γ.Profile, Γ.IsQuasiPerfectEq x) ∧ (∃ x : Γ.Profile, Γ.IsExtPerfectEq x) ∧
      ∃ x : Γ.Profile, ∀ i, x i ∈ (Γ.T i).seqPoly ∧
        ∀ y ∈ (Γ.T i).seqPoly, ip (Γ.uvec i x) y ≤ ip (Γ.uvec i x) (x i) := by sorry

end ProperEqExtensive.AppB
