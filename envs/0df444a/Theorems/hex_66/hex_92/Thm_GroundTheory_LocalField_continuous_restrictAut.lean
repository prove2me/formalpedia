-- Prove2me | Theorems.hex_66.hex_92.Thm_GroundTheory_LocalField_continuous_restrictAut
-- name    : GroundTheory.LocalField.continuous_restrictAut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:21:32.959134+00:00
-- url     : https://prove2.me/theorems/66926cc2-738f-5542-bb27-b52c5982c912
-- title:
--   Local Field: continuous restrict Aut
-- statement:
--   The Local Field construction uses the continuous restrict Aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateUnramified.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateUnramified.lean#L33-L47

import Mathlib
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_2f.hex_ee.Def_GroundTheory_LocalFields_LubinTateUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField Topology Filter
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

theorem GroundTheory.LocalField.continuous_restrictAut {E F : IntermediateField K Ω} (h : F ≤ E) [Normal K F] :
    Continuous (restrictAut h) := by sorry
