-- Prove2me | Theorems.hex_bb.hex_dd.Thm_GlobalTheory_GalOfCusp_compNorm_quadChar
-- name    : GlobalTheory.GalOfCusp.compNorm_quadChar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:36:06.041482+00:00
-- url     : https://prove2.me/theorems/bbddfc69-372e-571e-82da-4c39dffc632b
-- title:
--   Gal Of Cusp: comp Norm quad Char
-- statement:
--   The Gal Of Cusp construction uses the comp Norm quad Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ContinuousAdeleNorm.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ContinuousAdeleNorm.lean#L77-L80

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
import Theorems.hex_5c.hex_9b.Thm_Formalism_DivisionValues_compNorm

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

theorem GlobalTheory.GalOfCusp.compNorm_quadChar : compNorm E (quadChar E) = 1 := by sorry
