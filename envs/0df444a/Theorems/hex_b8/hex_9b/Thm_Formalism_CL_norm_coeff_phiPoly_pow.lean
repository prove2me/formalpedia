-- Prove2me | Theorems.hex_b8.hex_9b.Thm_Formalism_CL_norm_coeff_phiPoly_pow
-- name    : Formalism.CL.norm_coeff_phiPoly_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:12:58.919337+00:00
-- url     : https://prove2.me/theorems/b89be97e-e615-4c43-8936-667b85da038b
-- title:
--   CL: norm coeff phi Poly pow
-- statement:
--   The CL construction uses the norm coeff phi Poly pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L99-L105

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.CL.norm_coeff_phiPoly_pow (i j : ℕ) :
    ‖((phiPoly p) ^ i).coeff j‖ ≤ ((p : ℝ)⁻¹) ^ i * (p : ℝ) ^ (j / p) := by sorry
