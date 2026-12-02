-- Prove2me | Theorems.hex_89.hex_60.Thm_BSSN_gtrace_conformal_rescale
-- name    : BSSN.gtrace_conformal_rescale
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T13:33:34.976082+00:00
-- url     : https://prove2.me/theorems/8960c69a-49ba-463e-8d2f-46549c0be3d1
-- title:
--   The metric contraction of a conformal rescale: γ^ij (c γ_ij) = 3c
-- statement:
--   The metric contraction of a conformal rescale: gamma^ij (c gamma_ij) = 3 c for every real c.  Proof route: linearity of the contraction (gTrace_smul) reduces this to gTrace gamma gamma = 3, the dimension identity proven in the definition file via tr(gamma^-1 gamma) = tr(1).  This fixes the normalization of any conformal rescale of the spatial metric - the entry point to the conformal variables of the full BSSN system.
-- source:
--   Wikipedia, BSSN formalism, https://en.wikipedia.org/wiki/BSSN_formalism (source of the quoted statements, reproduced verbatim in the definition file) ('The text uses Einstein notation, where repeated indices indicate summation.'; 'Other tensor symbols written without indices represent the trace of the corresponding tensor such as π=gijπij.')

import Mathlib
import Definitions.hex_42.hex_5d.Def_BSSN

/-!
The BSSN formalism, step 1: the metric contraction of a conformal rescale.
-/

namespace BSSN

theorem gtrace_conformal_rescale (D : BSSN.BSSNData) (c : ℝ) :
    BSSN.gTrace D.gamma (c • D.gamma) = 3 * c := by sorry

end BSSN
