-- Prove2me | Theorems.hex_4c.hex_aa.Thm_PI_NGStepBBW_card_quot_prod
-- name    : PI.NGStepBBW.card_quot_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:23.007158+00:00
-- url     : https://prove2.me/theorems/4caa48f6-94fe-5435-beb3-0a80e0cf406b
-- title:
--   NGStep BBW: card quot prod
-- statement:
--   The NGStep BBW construction uses the card quot prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/MatIdxB.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/MatIdxB.lean#L36-L48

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

theorem PI.NGStepBBW.card_quot_prod {R : Type} [CommRing R] [IsDomain R] {ι : Type} (s : Finset ι) (d : ι → R)
    (hd : ∀ i ∈ s, d i ≠ 0) :
    Nat.card (R ⧸ Ideal.span {∏ i ∈ s, d i}) = ∏ i ∈ s, Nat.card (R ⧸ Ideal.span {d i}) := by sorry
