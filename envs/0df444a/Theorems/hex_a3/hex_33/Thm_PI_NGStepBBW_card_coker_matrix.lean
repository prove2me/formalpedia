-- Prove2me | Theorems.hex_a3.hex_33.Thm_PI_NGStepBBW_card_coker_matrix
-- name    : PI.NGStepBBW.card_coker_matrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:23.148193+00:00
-- url     : https://prove2.me/theorems/a333c908-6038-5189-8803-2a1eef3c5289
-- title:
--   NGStep BBW: card coker matrix
-- statement:
--   The NGStep BBW construction uses the card coker matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/MatIdxB.lean#L50-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/MatIdxB.lean#L50-L92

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

theorem PI.NGStepBBW.card_coker_matrix {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) R) (hA : A.det ≠ 0) :
    Nat.card ((Fin n → R) ⧸ LinearMap.range A.mulVecLin) = Nat.card (R ⧸ Ideal.span {A.det}) := by sorry
