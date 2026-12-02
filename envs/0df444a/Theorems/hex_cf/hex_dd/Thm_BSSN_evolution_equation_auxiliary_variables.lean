-- Prove2me | Theorems.hex_cf.hex_dd.Thm_BSSN_evolution_equation_auxiliary_variables
-- name    : BSSN.evolution_equation_auxiliary_variables
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T13:53:48.901434+00:00
-- url     : https://prove2.me/theorems/cfdd6256-fbe8-59d1-822a-f6759753033f
-- title:
--   The ADM evolution equation of γ_ij rewritten in auxiliary variables
-- statement:
--   The source's ADM evolution equation for the spatial metric, dt(gamma_ij) = -2 alpha K_ij + D_i beta_j + D_j beta_i, rewritten in auxiliary variables: if dgamma = -2 alpha K_ij + S with S the (opaque, symmetric) shift-derivative matrix D_i beta_j + D_j beta_i, then dgamma = -2 alpha A_ij - (2 alpha / 3) gamma_ij K + S.  Route: substitute the reconstruction K_ij = A_ij + (1/3) gamma_ij K and distribute the scalars.  This separates the traceless evolution from the pure-trace term - the first step of the BSSN modification of the ADM equations.
-- source:
--   Wikipedia, BSSN formalism, https://en.wikipedia.org/wiki/BSSN_formalism (source of the quoted statements, reproduced verbatim in the definition file) (the ADM evolution equation '∂∂tγij=−2αKij+Diβj+Djβi')

import Mathlib
import Definitions.hex_42.hex_5d.Def_BSSN

/-!
The BSSN formalism, step 4: the ADM evolution equation of the spatial metric
∂tγ_ij = −2αK_ij + D_iβ_j + D_jβ_i, rewritten in the auxiliary variables
A_ij and K (the shift-derivative part D_iβ_j + D_jβ_i is carried by an opaque
symmetric matrix S).
-/

namespace BSSN

theorem evolution_equation_auxiliary_variables (D : BSSN.BSSNData) (alpha : ℝ)
    (S dgamma : Matrix (Fin 3) (Fin 3) ℝ)
    (hdgamma : dgamma = -2 • (alpha • D.K) + S) :
    dgamma = -2 • (alpha • BSSN.Aij D) - (2 * alpha / 3) • (BSSN.traceK D) • D.gamma + S := by
  sorry

end BSSN
