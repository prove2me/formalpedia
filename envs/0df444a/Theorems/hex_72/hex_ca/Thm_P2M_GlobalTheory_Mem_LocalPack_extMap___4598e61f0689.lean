-- Prove2me | Theorems.hex_72.hex_ca.Thm_P2M_GlobalTheory_Mem_LocalPack_extMap___4598e61f0689
-- name    : P2M_GlobalTheory_Mem_LocalPack_extMap___4598e61f0689
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:30.746397+00:00
-- url     : https://prove2.me/theorems/72cadc0d-b1e0-534d-87e2-a4c15919ed8e
-- title:
--   P2 M Global Theory Mem Local Pack ext Map   4598e61f0689: P2 M Global Theory Mem Local Pack ext Map   4598e61f0689
-- statement:
--   The P2 M Global Theory Mem Local Pack ext Map   4598e61f0689 construction uses the P2 M Global Theory Mem Local Pack ext Map   4598e61f0689 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TieEmbeddingCastLevelTie.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TieEmbeddingCastLevelTie.lean#L26-L29

import Mathlib
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_9d.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_TiedRec
import Definitions.hex_c6.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieIwLevTieOf
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Definitions.hex_9e.hex_81.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_GTiedFOfIsRecCEv
import Definitions.hex_13.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecThm
import Definitions.hex_7c.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TieEmbeddingCastLevelTie
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LocalPack
attribute [local instance] Formalism.BasicNotions.factResChar Formalism.BasicNotions.Host.cmStar
variable {Os Ks O Kf O' Kf' : Type} [CommRing Os] [Field Ks] [Algebra Os Ks] [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Field Kf']
  [Algebra O' Kf']

theorem P2M_GlobalTheory_Mem_LocalPack_extMap___4598e61f0689 (X : ExtOf Os Ks O Kf) (eO : O ≃+* O') (eK : Kf ≃+* Kf')
    (hc : ∀ x, eK (algebraMap O Kf x) = algebraMap O' Kf' (eO x)) (hfrac : IsFractionRing O' Kf')
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal O') O') (x : Os) :
    (X.map eO eK hc hfrac hcomp).φ x = eO (X.φ x) := by sorry

alias «GlobalTheory».«Mem».«LocalPack».«extMap_φ» := P2M_GlobalTheory_Mem_LocalPack_extMap___4598e61f0689
