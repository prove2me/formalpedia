-- Prove2me | Theorems.hex_a4.hex_85.Thm_GroundTheory_Global_IdeleClassLimit_index_range_ideleClassNorm_dvd
-- name    : GroundTheory.Global.IdeleClassLimit.index_range_ideleClassNorm_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:21:01.195518+00:00
-- url     : https://prove2.me/theorems/a4851050-bcb6-5e33-8020-3761ac4d7dad
-- title:
--   Idele Class Limit: index range idele Class Norm dvd
-- statement:
--   The Idele Class Limit construction uses the index range idele Class Norm dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/NormLimitation.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/NormLimitation.lean#L70-L75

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
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield GroundTheory.LocalField.Abstract
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]

theorem GroundTheory.Global.IdeleClassLimit.index_range_ideleClassNorm_dvd :
    (FiniteSubfield.ideleClassNorm hKL.out).range.index ∣
      Nat.card (Abelianization (L.1 ≃ₐ[K.1] L.1)) := by sorry
