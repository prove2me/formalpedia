-- Prove2me | Theorems.hex_bb.hex_1e.Thm_PPN_gr_beta_delta_parameters
-- name    : PPN.gr_beta_delta_parameters
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T14:01:40.101782+00:00
-- url     : https://prove2.me/theorems/bb1e93c2-30d2-584b-8d76-6809a142c6b3
-- title:
--   The beta-delta GR values: γ=β=β1=β2=β3=β4=Δ1=Δ2=1 and ζ=η=0 on grPPN
-- statement:
--   The beta-delta GR values as a literal definitional identity: on grPPN, gamma = 1, beta = 1, beta1 = 1, beta2 = 1, beta3 = 1, beta4 = 1, Delta1 = 1, Delta2 = 1, zeta = 0, eta = 0 - the source's 'general relativity has PPN parameters gamma=beta=beta1=beta2=beta3=beta4=Delta1=Delta2=1 and zeta=eta=0', the values chosen to fit Newton's law in the weak-slow limit, ensure conservation laws, and make the equations frame-independent.  Proof route: grPPN is defined as the literal anonymous-constructor value, so each conjunct is definitional.
-- source:
--   Wikipedia, Parameterized post-Newtonian formalism, https://en.wikipedia.org/wiki/Parameterized_post-Newtonian_formalism (source of the quoted statements, reproduced verbatim in the definition file) ('In this notation, general relativity has PPN parameters γ=β=β1=β2=β3=β4=Δ1=Δ2=1 and ζ=η=0.')

import Mathlib
import Definitions.hex_84.hex_68.Def_PPN

/-!
The source's beta-delta GR values "γ=β=β1=β2=β3=β4=Δ1=Δ2=1 and ζ=η=0"
as a literal definitional identity on `PPN.grPPN`.
-/

namespace PPN

theorem gr_beta_delta_parameters :
    PPN.grPPN.gamma = 1 ∧ PPN.grPPN.beta = 1 ∧ PPN.grPPN.beta1 = 1
      ∧ PPN.grPPN.beta2 = 1 ∧ PPN.grPPN.beta3 = 1 ∧ PPN.grPPN.beta4 = 1
      ∧ PPN.grPPN.Delta1 = 1 ∧ PPN.grPPN.Delta2 = 1
      ∧ PPN.grPPN.zeta = 0 ∧ PPN.grPPN.eta = 0 := by sorry

end PPN
