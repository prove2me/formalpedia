-- Prove2me | Theorems.hex_68.hex_00.Thm_GlobalTheory_PrincipalDescent_algebraMap_dvd_of_mem_map_span
-- name    : GlobalTheory.PrincipalDescent.algebraMap_dvd_of_mem_map_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:36:46.283884+00:00
-- url     : https://prove2.me/theorems/6800e88f-ecea-5db7-bbfe-ec87f1bcb8c3
-- title:
--   Principal Descent: algebra Map dvd of mem map span
-- statement:
--   The Principal Descent construction uses the algebra Map dvd of mem map span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatPrincipalHeightOne.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatPrincipalHeightOne.lean#L22-L26

import Mathlib
import Definitions.hex_1a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemAssociatedOfMapEq
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormal
import Definitions.hex_f1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatPrincipalHeightOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PrincipalDescent

theorem GlobalTheory.PrincipalDescent.algebraMap_dvd_of_mem_map_span {R : Type} [CommRing R] (P : Ideal R) [P.IsPrime]
    {x y : R} (hx : algebraMap R (Localization.AtPrime P) x ∈
      (Ideal.span {y}).map (algebraMap R (Localization.AtPrime P))) :
    algebraMap R (Localization.AtPrime P) y ∣ algebraMap R (Localization.AtPrime P) x := by sorry
