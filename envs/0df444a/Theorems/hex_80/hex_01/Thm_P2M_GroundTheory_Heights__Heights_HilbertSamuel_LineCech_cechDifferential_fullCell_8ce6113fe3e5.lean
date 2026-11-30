-- Prove2me | Theorems.hex_80.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cechDifferential_fullCell_8ce6113fe3e5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cechDifferential_fullCell_8ce6113fe3e5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:08:33.676442+00:00
-- url     : https://prove2.me/theorems/8001579a-7ba6-5330-a2ab-df5b0a1d68d0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cech Differential full Cell 8ce6113fe3e5: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cech Differential full Cell 8ce6113f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cech Differential full Cell 8ce6113fe3e5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech cech Differential full Cell 8ce6113fe3e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L44-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L44-L60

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cechDifferential_fullCell_8ce6113fe3e5 (S : Type) [CommRing S] (M : Type) [AddCommGroup M] [Module (MRingOver S L) M]
    (w : KH.CechC S L M 0) :
    KH.cechD S L M 0 w c01 = KH.cellRes S M (face 0).1 c01.1 (w (face 0)) -
      KH.cellRes S M (face 1).1 c01.1 (w (face 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«cechDifferential_fullCell» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cechDifferential_fullCell_8ce6113fe3e5
