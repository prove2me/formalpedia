-- Prove2me | Theorems.hex_b7.hex_78.Thm_Formalism_MainNotions_LeviCoordinates_cn_lint_prod
-- name    : Formalism.MainNotions.LeviCoordinates.cn_lint_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:52:01.499178+00:00
-- url     : https://prove2.me/theorems/b778861d-9206-5ae4-8b8d-b0b445984573
-- title:
--   Levi Coordinates: cn lint prod
-- statement:
--   The Levi Coordinates construction uses the cn lint prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L10-L15

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Finset
open scoped ENNReal

theorem Formalism.MainNotions.LeviCoordinates.cn_lint_prod {a : ℕ} (h : Fin a → ℝ → ℝ) (hi : ∀ i, Integrable (h i)) (h0 : ∀ i t, 0 ≤ h i t) :
    ∫⁻ t : Fin a → ℝ, ENNReal.ofReal (∏ i, h i (t i)) = ENNReal.ofReal (∏ i, ∫ s, h i s) := by sorry
