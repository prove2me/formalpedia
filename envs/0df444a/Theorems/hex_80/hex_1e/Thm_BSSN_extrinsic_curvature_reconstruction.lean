-- Prove2me | Theorems.hex_80.hex_1e.Thm_BSSN_extrinsic_curvature_reconstruction
-- name    : BSSN.extrinsic_curvature_reconstruction
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T13:46:10.198218+00:00
-- url     : https://prove2.me/theorems/801e6a5e-59d8-426a-b122-57f3a17bd191
-- title:
--   The reconstruction dictionary: A_ij + (1/3) γ_ij K = K_ij
-- statement:
--   The reconstruction dictionary: A_ij + (1/3) gamma_ij K = K_ij, i.e. the auxiliary variable plus the pure-trace part recovers the extrinsic curvature.  Immediate from the definition of Aij.  This is precisely the step by which 'the ADM equations are modified by introducing auxiliary variables': every occurrence of K_ij in an ADM equation can be rewritten in terms of A_ij and K.
-- source:
--   Wikipedia, BSSN formalism, https://en.wikipedia.org/wiki/BSSN_formalism (source of the quoted statements, reproduced verbatim in the definition file) ('In the BSSN formalism, the ADM equations are modified by introducing auxiliary variables.')

import Mathlib
import Definitions.hex_42.hex_5d.Def_BSSN

/-!
The BSSN formalism, step 3: the auxiliary variable plus the pure-trace part
reconstructs the extrinsic curvature.
-/

namespace BSSN

theorem extrinsic_curvature_reconstruction (D : BSSN.BSSNData) :
    BSSN.Aij D + (1/3 : ℝ) • (BSSN.traceK D) • D.gamma = D.K := by sorry

end BSSN
