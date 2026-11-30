-- Prove2me | Theorems.hex_da.hex_90.Thm_Formalism_ZF_perron_verticalIntegrable
-- name    : Formalism.ZF.perron_verticalIntegrable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T10:40:49.733055+00:00
-- url     : https://prove2.me/theorems/da90613d-0795-469c-8cfa-889bac659eac
-- title:
--   ZF: perron vertical Integrable
-- statement:
--   The ZF construction uses the perron vertical Integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ZeroFreeRegion/ZetaLogDerivativeBounds/Perron.lean#L247-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ZeroFreeRegion/ZetaLogDerivativeBounds/Perron.lean#L247-L260

import Definitions.hex_56.hex_ef.Def_Formalism_ZeroFreeRegion_SmallHeightLogDeriv
import Definitions.hex_85.hex_33.Def_Formalism_ZetaNonvanishing_MellinSgen
import Definitions.hex_87.hex_96.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_Perron
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory Set Filter Topology ArithmeticFunction
open scoped LSeries.notation
noncomputable section
open Formalism Formalism.ZF

theorem Formalism.ZF.perron_verticalIntegrable {σ₀ : ℝ} (hσ : 1 < σ₀) :
    VerticalIntegrable (mellin (fun x : ℝ => (Formalism.Sz x : ℂ))) (-σ₀) := by sorry
