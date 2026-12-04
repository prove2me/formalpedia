-- Prove2me | Theorems.hex_5f.hex_2e.Thm_GlobalTheory_DensitySplit_hasDirichletDensity_one_of_subset
-- name    : GlobalTheory.DensitySplit.hasDirichletDensity_one_of_subset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:47:09.794479+00:00
-- url     : https://prove2.me/theorems/5f2e62eb-de41-5e38-96df-02fa59e6795e
-- title:
--   Density Split: has Dirichlet Density one of subset
-- statement:
--   The Density Split construction uses the has Dirichlet Density one of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullySplitPrimesDensityOne.lean#L49-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullySplitPrimesDensityOne.lean#L49-L59

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_08.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOne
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

theorem GlobalTheory.DensitySplit.hasDirichletDensity_one_of_subset {K : Type} [Field K] [NumberField K]
    {A B : Set (HeightOneSpectrum (𝓞 K))} (hAB : A ⊆ B) (hA : A.HasDirichletDensity 1) :
    B.HasDirichletDensity 1 := by sorry
