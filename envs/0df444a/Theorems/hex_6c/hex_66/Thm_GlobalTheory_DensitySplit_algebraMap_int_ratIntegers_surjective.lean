-- Prove2me | Theorems.hex_6c.hex_66.Thm_GlobalTheory_DensitySplit_algebraMap_int_ratIntegers_surjective
-- name    : GlobalTheory.DensitySplit.algebraMap_int_ratIntegers_surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:39:29.733662+00:00
-- url     : https://prove2.me/theorems/6c6648f4-1199-5414-9443-3ab9b66ced83
-- title:
--   Density Split: algebra Map int rat Integers surjective
-- statement:
--   The Density Split construction uses the algebra Map int rat Integers surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullySplitPrimesDensityOne.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullySplitPrimesDensityOne.lean#L27-L32

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_08.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.DensitySplit
open Filter Topology Set GroundTheory.Global

theorem GlobalTheory.DensitySplit.algebraMap_int_ratIntegers_surjective : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := by sorry
