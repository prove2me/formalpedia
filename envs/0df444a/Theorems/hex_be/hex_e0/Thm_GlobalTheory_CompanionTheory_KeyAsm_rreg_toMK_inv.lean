-- Prove2me | Theorems.hex_be.hex_e0.Thm_GlobalTheory_CompanionTheory_KeyAsm_rreg_toMK_inv
-- name    : GlobalTheory.CompanionTheory.KeyAsm.rreg_toMK_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:32.046157+00:00
-- url     : https://prove2.me/theorems/bee0f120-a80b-5d94-89ee-5af379aba2c2
-- title:
--   Key Asm: rreg to MK inv
-- statement:
--   The Key Asm construction uses the rreg to MK inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KeyPropositionOfComponents.lean#L226-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KeyPropositionOfComponents.lean#L226-L229

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KeyAsm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool}

theorem GlobalTheory.CompanionTheory.KeyAsm.rreg_toMK_inv (k : KG ε) (v : L2 ε) : rreg ε (toMK k) (rreg ε (toMK k⁻¹) v) = v := by sorry
