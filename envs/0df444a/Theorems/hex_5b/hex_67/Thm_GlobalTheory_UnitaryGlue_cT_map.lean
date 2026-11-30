-- Prove2me | Theorems.hex_5b.hex_67.Thm_GlobalTheory_UnitaryGlue_cT_map
-- name    : GlobalTheory.UnitaryGlue.cT_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:13:05.657129+00:00
-- url     : https://prove2.me/theorems/5b675d48-2992-5764-b9d5-9c2ec5adfa5c
-- title:
--   Unitary Glue: c T map
-- statement:
--   The Unitary Glue construction uses the c T map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/AdelicUnitaryExistsWithPrescribedParts.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/AdelicUnitaryExistsWithPrescribedParts.lean#L24-L28

import Mathlib
import Definitions.hex_15.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InfAdeleTensorBijective
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_4c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedParts
import Theorems.hex_11.hex_ac.Thm_Formalism_UG_P_cT_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitaryGlue
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.UnitaryGlue.cT_map {R A : Type} [CommRing R] [CommRing A] (p : R →+* A) (s : R →+* R) (t : A →+* A)
    (h : ∀ z, p (s z) = t (p z)) (M : Matrix n n R) :
    (Formalism.UG.cT s M).map p = Formalism.UG.cT t (M.map p) := by sorry
