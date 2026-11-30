-- Prove2me | Theorems.hex_da.hex_89.Thm_GlobalTheory_InverseHalfDifferent_ellT_ne_bot
-- name    : GlobalTheory.InverseHalfDifferent.ellT_ne_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:42:29.478333+00:00
-- url     : https://prove2.me/theorems/da892938-15a3-5a4e-a73b-94514ec1e790
-- title:
--   Inverse Half Different: ell T ne bot
-- statement:
--   The Inverse Half Different construction uses the ell T ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegersMemInverseHalfDifferent.lean#L89-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegersMemInverseHalfDifferent.lean#L89-L115

import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegersMemInverseHalfDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.InverseHalfDifferent
open Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric

theorem GlobalTheory.InverseHalfDifferent.ellT_ne_bot {D : D7} {M : IntermediateField ℚ ℂ} [NumberField M]
    (hM : ∀ (τ : D.what₂.Tau) (x : D.host.E), (embT D τ : D.host.E → ℂ) x ∈ M)
    (τ : D.what₂.Tau) : ellT D M τ ≠ ⊥ := by sorry
