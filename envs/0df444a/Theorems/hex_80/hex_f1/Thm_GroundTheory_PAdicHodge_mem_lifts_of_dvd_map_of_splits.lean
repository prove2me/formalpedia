-- Prove2me | Theorems.hex_80.hex_f1.Thm_GroundTheory_PAdicHodge_mem_lifts_of_dvd_map_of_splits
-- name    : GroundTheory.PAdicHodge.mem_lifts_of_dvd_map_of_splits
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:10:43.274033+00:00
-- url     : https://prove2.me/theorems/80f1cd90-6273-5c9d-b4a1-d1b7228cf104
-- title:
--   PAdic Hodge: mem lifts of dvd map of splits
-- statement:
--   The PAdic Hodge construction uses the mem lifts of dvd map of splits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorKAlg.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorKAlg.lean#L14-L20

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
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
open Polynomial TensorProduct
variable {R E : Type*} [Field R] [Field E]

theorem GroundTheory.PAdicHodge.mem_lifts_of_dvd_map_of_splits (i : R →+* E) {P : R[X]} (hP : P.Splits) (hP0 : P ≠ 0)
    {Q : E[X]} (hQ : Q.Monic) (hdvd : Q ∣ P.map i) : Q ∈ lifts i := by sorry
