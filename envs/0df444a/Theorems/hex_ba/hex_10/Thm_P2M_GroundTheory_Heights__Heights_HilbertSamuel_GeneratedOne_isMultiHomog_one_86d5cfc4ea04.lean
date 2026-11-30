-- Prove2me | Theorems.hex_ba.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedOne_isMultiHomog_one_86d5cfc4ea04
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedOne_isMultiHomog_one_86d5cfc4ea04
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:15:02.722517+00:00
-- url     : https://prove2.me/theorems/ba10ace6-7706-5c4a-a80d-4da5cad9efa1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated One is Multi Homog one 86d5cfc4ea04: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated One is Multi Homog one 86d5cfc4ea04
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated One is Multi Homog one 86d5cfc4ea04 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated One is Multi Homog one 86d5cfc4ea04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedOne.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedOne.lean#L26-L31

import Mathlib
import Definitions.hex_57.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedOne
import Definitions.hex_97.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedOne
import Theorems.hex_f3.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_one_62c28c716664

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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedOne
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedOne_isMultiHomog_one_86d5cfc4ea04 : IsMultiHomog (1 : MRingOver S ι) (fun _ => 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedOne».«isMultiHomog_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedOne_isMultiHomog_one_86d5cfc4ea04
