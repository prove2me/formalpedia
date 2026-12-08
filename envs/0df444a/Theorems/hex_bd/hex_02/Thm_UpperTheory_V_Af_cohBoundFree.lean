-- Prove2me | Theorems.hex_bd.hex_02.Thm_UpperTheory_V_Af_cohBoundFree
-- name    : UpperTheory.V.Af.cohBoundFree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:45:08.292419+00:00
-- url     : https://prove2.me/theorems/bd028da8-2404-5758-b1f0-f4a32a993f4b
-- title:
--   Af: coh Bound Free
-- statement:
--   The Af construction uses the coh Bound Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/CohBoundFree.lean#L93-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/CohBoundFree.lean#L93-L99

import Definitions.hex_cd.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_BddArith
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_08.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CohomologyRankEqHomologyRank
import Definitions.hex_97.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CohomologyBoundedEquiv
import Definitions.hex_35.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CohomologySumBound
import Definitions.hex_63.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CohomologyPartSplit
import Definitions.hex_ee.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CohomologyPartBoundOfSumBound
import Definitions.hex_a9.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CohomologyToCoinvariantsInjective
import Definitions.hex_de.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CohomologyToCoinvariantsSurjective
import Definitions.hex_d8.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ShapiroFunctorialOfCoinductionBijective
import Definitions.hex_ba.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrbitBoundOfShapiroFunctorial
import Definitions.hex_25.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AbsoluteBoundOfPartialBoundOfOrbitBound
import Definitions.hex_5b.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdelicCohomologyFiberCard
import Definitions.hex_05.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdelicCohomologyFiniteOrbitBound
import Definitions.hex_f8.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CardOhatQuotientNatCast
import Definitions.hex_aa.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LevelSubgroupIndexBoundOfCardOhat
import Definitions.hex_ab.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteAdelicDoubleCosets
import Definitions.hex_f9.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ArithmeticSubgroupLevelOne
import Definitions.hex_b0.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ArithmeticSubgroupsCommensurable
import Definitions.hex_03.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_CohBoundFree
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open NumberField IsDedekindDomain GlobalTheory.CuspRep CategoryTheory UpperTheory.V.Af UpperTheory.V.Af.CohB

theorem UpperTheory.V.Af.cohBoundFree :
    ∀ (F : Type) [Field F] [NumberField F], (IsTotallyComplex F ∨ IsTotallyReal F) → ∀ (n : ℕ) (Γ : Subgroup (GL (Fin n) F)),
      Γ.FiniteIndex → ∃ c A : ℕ, ∀ M : ℕ, 1 ≤ M → ∀ (d : ℕ) (ξ : GL (Fin n) F →* Matrix (Fin d) (Fin d) ℂ),
        cohDim Γ (KLev F n (3 * M)) ξ ≤ (c * M ^ A * d : ℕ) := by sorry
