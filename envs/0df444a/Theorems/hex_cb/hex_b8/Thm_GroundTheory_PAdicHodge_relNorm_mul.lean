-- Prove2me | Theorems.hex_cb.hex_b8.Thm_GroundTheory_PAdicHodge_relNorm_mul
-- name    : GroundTheory.PAdicHodge.relNorm_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:09.118422+00:00
-- url     : https://prove2.me/theorems/cbb8a944-14d3-57a6-bdec-4ecdbb4ef223
-- title:
--   PAdic Hodge: rel Norm mul
-- statement:
--   The PAdic Hodge construction uses the rel Norm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsDef.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsDef.lean#L79-L84

import Mathlib
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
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
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}

theorem GroundTheory.PAdicHodge.relNorm_mul {E E' : IntermediateField K Ω} (h : E ≤ E') {y z : Ω} (hy : y ∈ E')
    (hz : z ∈ E') : relNorm h (y * z) = relNorm h y * relNorm h z := by sorry
