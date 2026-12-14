-- Prove2me | Theorems.hex_ae.hex_66.Thm_GroundTheory_PAdicHodge_ACris_of_eq_algebraMap
-- name    : GroundTheory.PAdicHodge.ACris.of_eq_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:55:22.298502+00:00
-- url     : https://prove2.me/theorems/ae66a50a-5e14-59a0-b1d5-6d04141e044f
-- title:
--   ACris: of eq algebra Map
-- statement:
--   The ACris construction uses the of eq algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ACrisFrobFixed.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ACrisFrobFixed.lean#L80-L83

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
variable [CharZero K]
omit [CharZero K]

theorem GroundTheory.PAdicHodge.ACris.of_eq_algebraMap (t : ACrisZero K p) :
    _root_.AdicCompletion.of (Ideal.span {(p : ACrisZero K p)}) (ACrisZero K p) t =
      algebraMap (ACrisZero K p) (ACris K p) t := by sorry
