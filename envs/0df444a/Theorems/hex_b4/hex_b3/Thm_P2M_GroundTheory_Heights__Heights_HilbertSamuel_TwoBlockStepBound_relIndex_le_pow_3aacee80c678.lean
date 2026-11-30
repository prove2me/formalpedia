-- Prove2me | Theorems.hex_b4.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_relIndex_le_pow_3aacee80c678
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_relIndex_le_pow_3aacee80c678
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:28:34.55776+00:00
-- url     : https://prove2.me/theorems/b4b37b1a-813a-44f0-86c4-27210ecc2cfb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Bound rel Index le pow 3aacee80c678: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Bound rel Index le pow 3aacee80
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Bound rel Index le pow 3aacee80c678 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Bound rel Index le pow 3aacee80c678 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockStepBound.lean#L19-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockStepBound.lean#L19-L34

import Mathlib
import Definitions.hex_b4.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockStepBound
import Definitions.hex_6c.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLatticeNested
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_69.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenericFibre
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
import Definitions.hex_c7.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockStepBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockStepBound
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_relIndex_le_pow_3aacee80c678 {H K : Submodule ℤ Ω} [Module.Finite ℤ K] {N : ℕ} (hN : 0 < N)
    (hNK : ∀ u ∈ K, (N : Ω) * u ∈ H) :
    H.toAddSubgroup.relIndex K.toAddSubgroup ≠ 0 ∧
      H.toAddSubgroup.relIndex K.toAddSubgroup ≤ N ^ finrank ℤ K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockStepBound».«relIndex_le_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_relIndex_le_pow_3aacee80c678
