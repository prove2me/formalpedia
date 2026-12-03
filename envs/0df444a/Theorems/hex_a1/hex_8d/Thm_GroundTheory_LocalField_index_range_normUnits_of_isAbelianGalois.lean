-- Prove2me | Theorems.hex_a1.hex_8d.Thm_GroundTheory_LocalField_index_range_normUnits_of_isAbelianGalois
-- name    : GroundTheory.LocalField.index_range_normUnits_of_isAbelianGalois
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:10.456732+00:00
-- url     : https://prove2.me/theorems/a18d5920-f81c-5b63-b565-a6690650a4ef
-- title:
--   Local Field: index range norm Units of is Abelian Galois
-- statement:
--   The Local Field construction uses the index range norm Units of is Abelian Galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/NormCorrespondence.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/NormCorrespondence.lean#L15-L18

import Mathlib
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence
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
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

theorem GroundTheory.LocalField.index_range_normUnits_of_isAbelianGalois (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsAbelianGalois K L] : (normUnits K L).range.index = Module.finrank K L := by sorry
