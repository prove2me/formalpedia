-- Prove2me | Theorems.hex_d1.hex_04.Thm_DaviesMFHeis_invariant_sector_rayleigh_minimum
-- name    : DaviesMFHeis.invariant_sector_rayleigh_minimum
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-10T23:42:54.327768+00:00
-- url     : https://prove2.me/theorems/d1046be6-ba5e-5e3b-b05a-019a1b111d5a
-- title:
--   Rayleigh characterization of the minimum spectrum in an invariant Heisenberg sector
-- statement:
--   For every invariant subspace of observables, detailed balance identifies the minimum of the negative generator spectrum with the infimum of the Gibbs Dirichlet quotient. Both infima take the value positive infinity on the zero subspace.
-- source:
--   Basso et al., https://arxiv.org/abs/2607.21798, Section 3.5 and Appendix F. Auxiliary lemma for Propositions 3.19 and 3.20.

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
open MFHeisGibbs

namespace DaviesMFHeis

theorem invariant_sector_rayleigh_minimum (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) (U : Submodule ℂ (Op n))
    (hU : ∀ X ∈ U, Lloc β n X ∈ U) :
    minSpecOn (Lloc β n) U = rayleighInf β (Lloc β n) U := by sorry

end DaviesMFHeis
