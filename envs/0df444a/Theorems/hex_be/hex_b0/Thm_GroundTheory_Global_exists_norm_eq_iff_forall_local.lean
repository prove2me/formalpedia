-- Prove2me | Theorems.hex_be.hex_b0.Thm_GroundTheory_Global_exists_norm_eq_iff_forall_local
-- name    : GroundTheory.Global.exists_norm_eq_iff_forall_local
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:24:11.783481+00:00
-- url     : https://prove2.me/theorems/beb0d007-a1cf-5798-8247-aec9a87e03fb
-- title:
--   Global: exists norm eq iff forall local
-- statement:
--   The Global construction uses the exists norm eq iff forall local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HasseNorm.lean#L64-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HasseNorm.lean#L64-L78

import Mathlib
import Definitions.hex_ec.hex_04.Def_GroundTheory_GlobalFields_SecondInequality_Cyclic
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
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
open NumberField GroundTheory.GroupCoh Module IsDedekindDomain AdeleBaseChange
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.exists_norm_eq_iff_forall_local [IsCyclic Gal(L/K)] {x : K} (hx : x ≠ 0) :
    (∃ y : L, Algebra.norm K y = x) ↔
      (∀ v, IdeleGroup.finiteProj v (IdeleGroup.diagonal K (Units.mk0 x hx)) ∈
          (IdeleNorm.finiteLocalNorm L v).range) ∧
        ∀ v, IdeleGroup.infiniteProj v (IdeleGroup.diagonal K (Units.mk0 x hx)) ∈
          (IdeleNorm.infiniteLocalNorm L v).range := by sorry
