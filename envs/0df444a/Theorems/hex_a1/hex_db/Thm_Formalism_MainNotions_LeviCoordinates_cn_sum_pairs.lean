-- Prove2me | Theorems.hex_a1.hex_db.Thm_Formalism_MainNotions_LeviCoordinates_cn_sum_pairs
-- name    : Formalism.MainNotions.LeviCoordinates.cn_sum_pairs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:21:55.909316+00:00
-- url     : https://prove2.me/theorems/a1db4263-5162-55b5-aa36-1ca478f32876
-- title:
--   Levi Coordinates: cn sum pairs
-- statement:
--   The Levi Coordinates construction uses the cn sum pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean#L66-L70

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

theorem Formalism.MainNotions.LeviCoordinates.cn_sum_pairs {a : ℕ} (F : Fin a → Fin a → ℕ) :
    ∑ p : {p : Fin a × Fin a // p.1 < p.2}, F p.1.1 p.1.2 = ∑ x, ∑ y with x < y, F x y := by sorry
