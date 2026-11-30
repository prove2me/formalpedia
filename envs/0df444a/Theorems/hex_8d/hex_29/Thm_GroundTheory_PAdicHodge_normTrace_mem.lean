-- Prove2me | Theorems.hex_8d.hex_29.Thm_GroundTheory_PAdicHodge_normTrace_mem
-- name    : GroundTheory.PAdicHodge.normTrace_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:33:08.570688+00:00
-- url     : https://prove2.me/theorems/8d29bee6-968a-4f66-aea3-fc4c434e9d1a
-- title:
--   PAdic Hodge: norm Trace mem
-- statement:
--   The PAdic Hodge construction uses the norm Trace mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/NormalizedTrace.lean#L274-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/NormalizedTrace.lean#L274-L275

import Mathlib
import Definitions.hex_e1.hex_ec.Def_GroundTheory_PAdicHodge_GaloisOnCp
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open Polynomial Module IntermediateField
noncomputable section
variable {B₀ Ω : Type*} [Field B₀] [Field Ω] [Algebra B₀ Ω]

theorem GroundTheory.PAdicHodge.normTrace_mem (k : IntermediateField B₀ Ω) (y : Ω) : normTrace k y ∈ k := by sorry
