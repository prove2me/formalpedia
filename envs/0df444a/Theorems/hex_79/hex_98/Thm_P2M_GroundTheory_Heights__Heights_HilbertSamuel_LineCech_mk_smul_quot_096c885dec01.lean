-- Prove2me | Theorems.hex_79.hex_98.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mk_smul_quot_096c885dec01
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mk_smul_quot_096c885dec01
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:14:52.944056+00:00
-- url     : https://prove2.me/theorems/7998b724-8e54-5e06-9944-a716ec600c9e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mk smul quot 096c885dec01: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mk smul quot 096c885dec01
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mk smul quot 096c885dec01 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mk smul quot 096c885dec01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L120-L122

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
variable (S : Type) [CommRing S]
variable {S}
variable (S)
variable {S}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mk_smul_quot_096c885dec01 (r p : MRingOver S L) :
    r • (Ideal.Quotient.mk ⊥ p : QM S) = Ideal.Quotient.mk ⊥ (r * p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«mk_smul_quot» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mk_smul_quot_096c885dec01
