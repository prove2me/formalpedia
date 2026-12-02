-- Prove2me | Theorems.hex_a2.hex_78.Thm_BSSN_auxiliary_traceless
-- name    : BSSN.auxiliary_traceless
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T13:39:54.181161+00:00
-- url     : https://prove2.me/theorems/a278a9c8-3283-5a67-a762-2ecd19ec8dea
-- title:
--   The auxiliary variable is traceless: γ^ij A_ij = 0
-- statement:
--   The auxiliary variable is traceless: gamma^ij A_ij = 0 for A_ij = K_ij - (1/3) gamma_ij K.  Proof route: linearity of the contraction (gTrace_sub, gTrace_smul) gives gamma^ij A_ij = K - (1/3) K * (gamma^ij gamma_ij) = K - K = 0 by the trace-3 identity.  This is the defining property separating the auxiliary variable's evolution from the pure-trace dynamics - the reason the BSSN modification introduces auxiliary variables at all.
-- source:
--   Wikipedia, BSSN formalism, https://en.wikipedia.org/wiki/BSSN_formalism (source of the quoted statements, reproduced verbatim in the definition file) ('In the BSSN formalism, the ADM equations are modified by introducing auxiliary variables.')

import Mathlib
import Definitions.hex_42.hex_5d.Def_BSSN

/-!
The BSSN formalism, step 2: the auxiliary variable A_ij = K_ij − (1/3) γ_ij K is
traceless: γ^ij A_ij = 0.
-/

namespace BSSN

theorem auxiliary_traceless (D : BSSN.BSSNData) :
    BSSN.gTrace D.gamma (BSSN.Aij D) = 0 := by sorry

end BSSN
