-- Prove2me | Theorems.hex_72.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cellMonoid_le_fullCell_2a96ec3146a0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cellMonoid_le_fullCell_2a96ec3146a0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:08:33.603055+00:00
-- url     : https://prove2.me/theorems/72645de8-2e97-5aa5-9a9d-6758da522430
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cell Monoid le full Cell 2a96ec3146a0: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cell Monoid le full Cell 2a96ec3146a0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cell Monoid le full Cell 2a96ec3146a0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cell Monoid le full Cell 2a96ec3146a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L68-L72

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cellMonoid_le_fullCell_2a96ec3146a0 (S : Type) [CommRing S] (i : Fin 2) :
    KH.cellMon S (face i).1 ≤ KH.cellMon S c01.1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«cellMonoid_le_fullCell» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cellMonoid_le_fullCell_2a96ec3146a0
