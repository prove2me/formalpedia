-- Prove2me | Theorems.hex_c2.hex_02.Thm_P2M_MainStatements_WeightKernel_Dec_DBase_ncard_biUnion_le__11c3403ef29a
-- name    : P2M_MainStatements_WeightKernel_Dec_DBase_ncard_biUnion_le__11c3403ef29a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:43:26.227006+00:00
-- url     : https://prove2.me/theorems/c2023990-6278-5b30-9ab0-74aa3c4a64f6
-- title:
--   P2 M Main Statements Weight Kernel Dec DBase ncard bi Union le  11c3403ef29a: P2 M Main Statements Weight Kernel Dec DBase ncard bi Union le  11c3403ef29a
-- statement:
--   The P2 M Main Statements Weight Kernel Dec DBase ncard bi Union le  11c3403ef29a construction uses the P2 M Main Statements Weight Kernel Dec DBase ncard bi Union le  11c3403ef29a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/NcardBiUnionLe.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/NcardBiUnionLe.lean#L14-L21

import Definitions.hex_2d.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_Variation
import Definitions.hex_30.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLatticePointsInSiegelSetBoundStatement
import Definitions.hex_97.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_NcardBiUnionLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain Matrix
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.RapidDecay GlobalTheory.CompanionTheory.RegInt
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.TruncKer GlobalTheory.Cusp
open scoped Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.Dec MainStatements.WeightKernel.Dec.DBase

theorem P2M_MainStatements_WeightKernel_Dec_DBase_ncard_biUnion_le__11c3403ef29a {α ι : Type*} (I : Finset ι) (S : ι → Set α) (h : ∀ i ∈ I, (S i).Finite) :
    (⋃ i ∈ I, S i).ncard ≤ ∑ i ∈ I, (S i).ncard := by sorry

alias «MainStatements».«WeightKernel».«Dec».«DBase».«ncard_biUnion_le'» := P2M_MainStatements_WeightKernel_Dec_DBase_ncard_biUnion_le__11c3403ef29a
