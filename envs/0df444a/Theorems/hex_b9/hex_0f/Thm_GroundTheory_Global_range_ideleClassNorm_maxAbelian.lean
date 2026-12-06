-- Prove2me | Theorems.hex_b9.hex_0f.Thm_GroundTheory_Global_range_ideleClassNorm_maxAbelian
-- name    : GroundTheory.Global.range_ideleClassNorm_maxAbelian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:20:21.175648+00:00
-- url     : https://prove2.me/theorems/b90f6333-01c1-5609-9019-2b302b430681
-- title:
--   Global: range idele Class Norm max Abelian
-- statement:
--   The Global construction uses the range idele Class Norm max Abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/NormLimitation.lean#L136-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/NormLimitation.lean#L136-L155

import Mathlib
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_ef.hex_fd.Def_GroundTheory_GlobalFields_ExistenceTheorem_NormLimitation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup AdeleBaseChange
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
universe u
variable {K M : Type u} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem GroundTheory.Global.range_ideleClassNorm_maxAbelian :
    (ideleClassNorm K (maxAbelian K M)).range = (ideleClassNorm K M).range := by sorry
