-- Prove2me | Theorems.hex_74.hex_00.Thm_GroundTheory_ProfCoh_cohomologyMap_kummerSequenceRes_g_apply
-- name    : GroundTheory.ProfCoh.cohomologyMap_kummerSequenceRes_g_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:39:08.430115+00:00
-- url     : https://prove2.me/theorems/7400ded9-e71f-5dcb-9e36-1160662139e7
-- title:
--   Prof Coh: cohomology Map kummer Sequence Res g apply
-- statement:
--   The Prof Coh construction uses the cohomology Map kummer Sequence Res g apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/KummerOpen.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/KummerOpen.lean#L41-L49

import Mathlib
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_07.hex_64.Def_GroundTheory_ProfiniteCohomology_TorsionDualFinite
import Definitions.hex_e6.hex_65.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_KummerOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] (n : ℕ)
  (V : Subgroup Gal(Ksep/K))

theorem GroundTheory.ProfCoh.cohomologyMap_kummerSequenceRes_g_apply (i : ℕ)
    (y : cohomology (kummerSequenceRes (K := K) (Ksep := Ksep) n V).X₂ i) :
    (cohomologyMap (kummerSequenceRes (K := K) (Ksep := Ksep) n V).g i).hom y = n • y := by sorry
