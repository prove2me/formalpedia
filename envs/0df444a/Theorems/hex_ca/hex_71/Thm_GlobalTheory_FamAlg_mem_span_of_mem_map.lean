-- Prove2me | Theorems.hex_ca.hex_71.Thm_GlobalTheory_FamAlg_mem_span_of_mem_map
-- name    : GlobalTheory.FamAlg.mem_span_of_mem_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:12:52.290363+00:00
-- url     : https://prove2.me/theorems/ca71a45e-8a39-43f8-941b-eed4bc036ef5
-- title:
--   Fam Alg: mem span of mem map
-- statement:
--   The Fam Alg construction uses the mem span of mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HomogeneousComponentMemVanIdeal.lean#L62-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HomogeneousComponentMemVanIdeal.lean#L62-L78

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousComponentMemVanIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.FamAlg
open Module MvPolynomial GlobalTheory.Semicont

theorem GlobalTheory.FamAlg.mem_span_of_mem_map {σ R K : Type} [CommRing R] [CommRing K] (x : R →+* K)
    (J : Ideal (MvPolynomial σ R)) {F : MvPolynomial σ K} (hF : F ∈ J.map (map x)) :
    F ∈ Submodule.span K (map x '' (J : Set (MvPolynomial σ R))) := by sorry
