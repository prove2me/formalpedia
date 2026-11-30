-- Prove2me | Theorems.hex_a7.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftQuotientBound_proof_cf481900666c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftQuotientBound_proof_cf481900666c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:13:02.571543+00:00
-- url     : https://prove2.me/theorems/a7c5673c-abca-49a2-95db-3e34e1c202e9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Quotient Bound proof cf481900666c: P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Quotient Bound proof cf481900666c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Quotient Bound proof cf481900666c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Shift Quotient Bound proof cf481900666c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftQuotientBound.lean#L74-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftQuotientBound.lean#L74-L119

import Mathlib
import Definitions.hex_49.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftQuotientBound
import Definitions.hex_fe.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneRegularSection
import Definitions.hex_0e.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftSectionBound
import Definitions.hex_08.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftQuotientBound
import Theorems.hex_70.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartDenominator_proof_bf9949ab67ca
import Theorems.hex_a5.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneSectionBound_proof_0c004579f196
import Theorems.hex_74.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftSectionBound_proof_e7429afe7cbc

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftQuotientBound_proof_cf481900666c (hfin : SectionLatticeFinite.Statement) (hQ : HyperplaneQuotientBound.Statement)
    (hR : HyperplaneRegularSection.Statement) : ShiftQuotientBound.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ShiftQuotientBound».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftQuotientBound_proof_cf481900666c
