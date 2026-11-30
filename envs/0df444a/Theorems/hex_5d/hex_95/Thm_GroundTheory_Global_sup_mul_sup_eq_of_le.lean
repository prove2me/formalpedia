-- Prove2me | Theorems.hex_5d.hex_95.Thm_GroundTheory_Global_sup_mul_sup_eq_of_le
-- name    : GroundTheory.Global.sup_mul_sup_eq_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T08:43:47.184217+00:00
-- url     : https://prove2.me/theorems/5d95ca1a-155c-40af-8257-bfd311da1dff
-- title:
--   Global: sup mul sup eq of le
-- statement:
--   The Global construction uses the sup mul sup eq of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingDivisorSum.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingDivisorSum.lean#L54-L64

import Mathlib
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_55.hex_a8.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingDivisorSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Ideal Complex Filter Topology
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.sup_mul_sup_eq_of_le {R : Type*} [CommRing R] {I J D : Ideal R} (hIJ : I ⊔ J = ⊤)
    (hD : I * J ≤ D) : (D ⊔ I) * (D ⊔ J) = D := by sorry
