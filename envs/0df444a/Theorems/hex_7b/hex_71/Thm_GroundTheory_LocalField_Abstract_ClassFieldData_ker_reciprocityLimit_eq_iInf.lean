-- Prove2me | Theorems.hex_7b.hex_71.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_ker_reciprocityLimit_eq_iInf
-- name    : GroundTheory.LocalField.Abstract.ClassFieldData.ker_reciprocityLimit_eq_iInf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:16:12.478708+00:00
-- url     : https://prove2.me/theorems/7b718b93-9314-4db8-a499-5857b572a759
-- title:
--   Class Field Data: ker reciprocity Limit eq i Inf
-- statement:
--   The Class Field Data construction uses the ker reciprocity Limit eq i Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/ReciprocityAbelianizationRestrictReciprocityLimi.lean#L231-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/ReciprocityAbelianizationRestrictReciprocityLimi.lean#L231-L236

import Mathlib
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  (D : ClassFieldData G A) (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
variable (K : OpenSubgroup G)
variable {K}

theorem GroundTheory.LocalField.Abstract.ClassFieldData.ker_reciprocityLimit_eq_iInf :
    (D.reciprocityLimit hax K).ker = ⨅ L : {L : OpenSubgroup G // L ≤ K}, normGroup A K L.1 := by sorry
