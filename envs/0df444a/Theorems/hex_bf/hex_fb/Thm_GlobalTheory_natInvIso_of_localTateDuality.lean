-- Prove2me | Theorems.hex_bf.hex_fb.Thm_GlobalTheory_natInvIso_of_localTateDuality
-- name    : GlobalTheory.natInvIso_of_localTateDuality
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:38:35.954401+00:00
-- url     : https://prove2.me/theorems/bffb7c11-8ba8-5a54-a594-20eda7127b7c
-- title:
--   Global Theory: nat Inv Iso of local Tate Duality
-- statement:
--   The Global Theory construction uses the nat Inv Iso of local Tate Duality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatInvIsoOfLocalTateDualityCyclotomicTwist.lean#L15-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatInvIsoOfLocalTateDualityCyclotomicTwist.lean#L15-L55

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Definitions.hex_ed.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearMapContinuousOfCompactSpaceOfFiniteStatement
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivDvrFgModuleStructureStatement
import Definitions.hex_c1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGeneratorH2TwistStatement
import Definitions.hex_86.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EveryGeneratorH2TwistStatement
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatInvIsoOfLocalTateDualityCyclotomicTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.FunctorialityH2
open GlobalTheory

theorem GlobalTheory.natInvIso_of_localTateDuality (hT : Formalism.GaloisCohomology.LocalTateDualityK) : NatInvIso := by sorry
