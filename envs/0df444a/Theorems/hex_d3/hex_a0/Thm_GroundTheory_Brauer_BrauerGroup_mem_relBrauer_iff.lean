-- Prove2me | Theorems.hex_d3.hex_a0.Thm_GroundTheory_Brauer_BrauerGroup_mem_relBrauer_iff
-- name    : GroundTheory.Brauer.BrauerGroup.mem_relBrauer_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T00:31:39.918635+00:00
-- url     : https://prove2.me/theorems/d3a0532c-f1d1-48be-8ad4-73552ebb7edb
-- title:
--   Brauer Group: mem rel Brauer iff
-- statement:
--   The Brauer Group construction uses the mem rel Brauer iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/BaseChange.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/BaseChange.lean#L71-L73

import Mathlib
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_be.hex_52.Def_GroundTheory_Brauer_BaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Brauer
open TensorProduct
universe u v
open GroundTheory.Brauer.BrauerGroup
variable (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L]
variable {K L}

theorem GroundTheory.Brauer.BrauerGroup.mem_relBrauer_iff (x : BrauerGroup.{u, u} K) :
    x ∈ relBrauer K L ↔ baseChange K L x = 1 := by sorry
