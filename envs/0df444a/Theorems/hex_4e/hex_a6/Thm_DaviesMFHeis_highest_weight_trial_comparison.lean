-- Prove2me | Theorems.hex_4e.hex_a6.Thm_DaviesMFHeis_highest_weight_trial_comparison
-- name    : DaviesMFHeis.highest_weight_trial_comparison
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-10T23:49:02.447924+00:00
-- url     : https://prove2.me/theorems/4ea63edc-1335-5b00-aab9-45a9e06af7e4
-- title:
--   Highest-weight trial comparison between angular ranks
-- statement:
--   Every highest-weight observable of angular rank b has a trial observable at any lower highest weight a, with equal Gibbs norm and no greater Davies Dirichlet energy. The comparison is valid at every positive size.
-- source:
--   Basso et al., https://arxiv.org/abs/2607.21798, Section 3.5 and Appendix F. Auxiliary lemma for Propositions 3.19 and 3.20.

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
open MFHeisGibbs

namespace DaviesMFHeis

theorem highest_weight_trial_comparison (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (a b : ℕ) (hab : a ≤ b) (X : Op n) (hX : X ∈ Asec2 n b b) :
    ∃ Y ∈ Asec2 n a a, kmsNormSq β Y = kmsNormSq β X ∧ dirichlet β (Lloc β n) Y ≤ dirichlet β (Lloc β n) X := by sorry

end DaviesMFHeis
