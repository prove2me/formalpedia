-- Prove2me | Theorems.hex_c2.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_line_8a9ebf7c02bb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_line_8a9ebf7c02bb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:26:47.937953+00:00
-- url     : https://prove2.me/theorems/c22cce6b-7e97-52c1-aa8c-b2e65017399d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel ample V line 8a9ebf7c02bb: P2 M Ground Theory Heights  Heights Hilbert Samuel ample V line 8a9ebf7c02bb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel ample V line 8a9ebf7c02bb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel ample V line 8a9ebf7c02bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L340-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L340-L345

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
open LineCech

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_line_8a9ebf7c02bb (S : Type) [CommRing S] :
    KH.AmpleV S (⊥ : Ideal (MRingOver S (GlobalTheory (Fin 2)))) (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ampleV_line» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_line_8a9ebf7c02bb
