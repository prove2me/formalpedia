-- Prove2me | Theorems.hex_65.hex_85.Thm_GlobalTheory_OrbitSumInt_exists_compact_reach
-- name    : GlobalTheory.OrbitSumInt.exists_compact_reach
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:58:03.404802+00:00
-- url     : https://prove2.me/theorems/6585ae89-5186-5dde-a61f-8361461aadf9
-- title:
--   Orbit Sum Int: exists compact reach
-- statement:
--   The Orbit Sum Int construction uses the exists compact reach property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralHermitianOrbitSumFixedLengthLtTop.lean#L18-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralHermitianOrbitSumFixedLengthLtTop.lean#L18-L42

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_d6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WittTheoremAdelicOneVector
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_94.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAdelicUnitaryComplementRangeStabiliser
import Definitions.hex_45.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsReflection
import Definitions.hex_16.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicUnitaryGroupStabilisersUnimodular
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabTransitiveOfLemmas
import Definitions.hex_b7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHermitianOrbitSumFixedLengthLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped TensorProduct ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.OrbitSumInt

theorem GlobalTheory.OrbitSumInt.exists_compact_reach {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [MulAction G X] [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [ContinuousSMul G X] (x0 : X) (hcl : IsClosed (MulAction.orbit G x0))
    (K : Set X) (hK : IsCompact K) :
    ∃ C : Set G, IsCompact C ∧ ∀ g : G, g • x0 ∈ K → ∃ c ∈ C, c • x0 = g • x0 := by sorry
