-- Prove2me | Theorems.hex_ba.hex_d0.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbEquiv_of
-- name    : GroundTheory.LocalField.Abstract.ClassFieldData.reciprocityAbEquiv_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:14:33.264525+00:00
-- url     : https://prove2.me/theorems/bad0eeed-89e6-46e8-909d-b7fc925b58fb
-- title:
--   Class Field Data: reciprocity Ab Equiv of
-- statement:
--   The Class Field Data construction uses the reciprocity Ab Equiv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/Isomorphism.lean#L150-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/Isomorphism.lean#L150-L152

import Mathlib
import Definitions.hex_78.hex_7c.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_IsoPGroup
import Definitions.hex_7d.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TransferOfCompSubtype
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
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
open ProfiniteInteger MulAction
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  {D : ClassFieldData G A}
variable {K L : OpenSubgroup G} (hLK : L ≤ K) [((L : Subgroup G).subgroupOf K).Normal]
  (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]

theorem GroundTheory.LocalField.Abstract.ClassFieldData.reciprocityAbEquiv_of (q : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) :
    D.reciprocityAbEquiv hLK hax (Abelianization.of q) = D.reciprocity hLK hax q := by sorry
