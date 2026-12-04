-- Prove2me | Theorems.hex_89.hex_38.Thm_GlobalTheory_GalOfCusp_ideleMap_ideleNorm
-- name    : GlobalTheory.GalOfCusp.ideleMap_ideleNorm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:35:47.133745+00:00
-- url     : https://prove2.me/theorems/8938324f-bddb-54f3-91d9-4c4e860bc2af
-- title:
--   Gal Of Cusp: idele Map idele Norm
-- statement:
--   The Gal Of Cusp construction uses the idele Map idele Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ContinuousAdeleNorm.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ContinuousAdeleNorm.lean#L56-L57

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryHeckeBaseChange
open scoped TensorProduct Topology HeckeCharacterZeroLocus.ThmBIn
open GlobalTheory GlobalTheory.GalOfCusp
variable (E : Type) [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.GalOfCusp.ideleMap_ideleNorm (x : Ideles E) : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.ideleMap _ E (ideleNorm E x) =
    x * GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.ideleConj (maximalRealSubfield E) E x := by sorry
