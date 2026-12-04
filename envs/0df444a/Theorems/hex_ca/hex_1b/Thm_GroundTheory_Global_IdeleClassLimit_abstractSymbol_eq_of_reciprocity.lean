-- Prove2me | Theorems.hex_ca.hex_1b.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_eq_of_reciprocity
-- name    : GroundTheory.Global.IdeleClassLimit.abstractSymbol_eq_of_reciprocity
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:06:19.187705+00:00
-- url     : https://prove2.me/theorems/ca1b3e00-bc35-5da9-a318-92d2bac3d8d9
-- title:
--   Idele Class Limit: abstract Symbol eq of reciprocity
-- statement:
--   The Idele Class Limit construction uses the abstract Symbol eq of reciprocity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/InfKerDegreeLeOfLeSupZhatField.lean#L81-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/InfKerDegreeLeOfLeSupZhatField.lean#L81-L93

import Mathlib
import Definitions.hex_72.hex_6b.Def_GroundTheory_GlobalFields_IdeleClassGroup_Theory
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Theorems.hex_5e.hex_df.Thm_GroundTheory_Global_IdeleClassLimit_classFieldAxiom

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
open NumberField IntermediateField GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield RationalSymbol CyclotomicSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]

theorem GroundTheory.Global.IdeleClassLimit.abstractSymbol_eq_of_reciprocity (c : IdeleClassGroup K.1) (g : K.1.fixingSubgroup)
    (h : classFieldTheory.toClassFieldData.reciprocity (openSubgroup_le hKL.out)
        classFieldTheory.classFieldAxiom
        (QuotientGroup.mk (s := (L.openSubgroup : Subgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)).subgroupOf K.openSubgroup) g) =
      normClass K L c) :
    abstractSymbol K L c = Abelianization.of (restrictHom g) := by sorry
