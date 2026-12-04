-- Prove2me | Theorems.hex_a1.hex_c5.Thm_GroundTheory_LocalField_isAbelianGalois_sup
-- name    : GroundTheory.LocalField.isAbelianGalois_sup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:17:22.257026+00:00
-- url     : https://prove2.me/theorems/a1c50ddd-0f90-5ee4-b1ce-e22e898ad0d0
-- title:
--   Local Field: is Abelian Galois sup
-- statement:
--   The Local Field construction uses the is Abelian Galois sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/NormCorrespondence.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/NormCorrespondence.lean#L25-L28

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
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GroundTheory.LocalField.isAbelianGalois_sup (L L' : IntermediateField K Ω) [IsAbelianGalois K L]
    [IsAbelianGalois K L'] : IsAbelianGalois K (L ⊔ L' : IntermediateField K Ω) := by sorry
