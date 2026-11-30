-- Prove2me | Theorems.hex_a3.hex_61.Thm_GroundTheory_ProfCoh_extensionEmbeddingOfIsReal_algebraMap
-- name    : GroundTheory.ProfCoh.extensionEmbeddingOfIsReal_algebraMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T23:50:12.822132+00:00
-- url     : https://prove2.me/theorems/a361be27-9787-4e90-b13f-86636048c555
-- title:
--   Prof Coh: extension Embedding Of Is Real algebra Map
-- statement:
--   The Prof Coh construction uses the extension Embedding Of Is Real algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/ExtensionEmbeddingOfIsRealAlgebraMap.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/ExtensionEmbeddingOfIsRealAlgebraMap.lean#L73-L75

import Mathlib
import Definitions.hex_44.hex_39.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_ExtensionEmbeddingOfIsRealAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]

theorem GroundTheory.ProfCoh.extensionEmbeddingOfIsReal_algebraMap {v : InfinitePlace K} (hv : v.IsReal) (x : K) :
    Completion.extensionEmbeddingOfIsReal hv (algebraMap K v.Completion x) = embedding_of_isReal hv x := by sorry
