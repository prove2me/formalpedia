-- Prove2me | Theorems.hex_54.hex_43.Thm_PI_NGStepBBW_card_quot_span_mul
-- name    : PI.NGStepBBW.card_quot_span_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:23.480585+00:00
-- url     : https://prove2.me/theorems/544385cf-d5ea-5150-97b7-e7c0fb75cce9
-- title:
--   NGStep BBW: card quot span mul
-- statement:
--   The NGStep BBW construction uses the card quot span mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/MatIdxB.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/MatIdxB.lean#L10-L34

import Mathlib
import Definitions.hex_23.hex_35.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SmithMat
import Definitions.hex_ae.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_MatIdxB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NGStepBBW

theorem PI.NGStepBBW.card_quot_span_mul {R : Type} [CommRing R] [IsDomain R] {a : R} (ha : a ≠ 0) (b : R) :
    Nat.card (R ⧸ Ideal.span {a * b}) = Nat.card (R ⧸ Ideal.span {a}) * Nat.card (R ⧸ Ideal.span {b}) := by sorry
