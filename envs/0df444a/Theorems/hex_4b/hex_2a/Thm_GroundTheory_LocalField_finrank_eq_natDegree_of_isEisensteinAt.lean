-- Prove2me | Theorems.hex_4b.hex_2a.Thm_GroundTheory_LocalField_finrank_eq_natDegree_of_isEisensteinAt
-- name    : GroundTheory.LocalField.finrank_eq_natDegree_of_isEisensteinAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T13:00:04.708112+00:00
-- url     : https://prove2.me/theorems/4b2a9bd4-6947-50d0-b867-ad9ca612f3d2
-- title:
--   Local Field: finrank eq nat Degree of is Eisenstein At
-- statement:
--   The Local Field construction uses the finrank eq nat Degree of is Eisenstein At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/Eisenstein.lean#L341-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/Eisenstein.lean#L341-L343

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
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
open ValuativeRel Polynomial IsDiscreteValuationRing
open scoped _root_.IntermediateField
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  {f : 𝒪[K][X]}
variable (hf : f.IsEisensteinAt (IsLocalRing.maximalIdeal 𝒪[K])) (hn : 0 < f.natDegree)
  {α : L} (hα : aeval α f = 0)
include hf hn hα
variable (hgen : K⟮α⟯ = ⊤)
include hgen

theorem GroundTheory.LocalField.finrank_eq_natDegree_of_isEisensteinAt : Module.finrank K L = f.natDegree := by sorry
