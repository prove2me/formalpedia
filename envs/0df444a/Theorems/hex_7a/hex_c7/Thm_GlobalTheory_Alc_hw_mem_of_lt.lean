-- Prove2me | Theorems.hex_7a.hex_c7.Thm_GlobalTheory_Alc_hw_mem_of_lt
-- name    : GlobalTheory.Alc.hw_mem_of_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:10:43.17779+00:00
-- url     : https://prove2.me/theorems/7ac7fece-a8dc-5a61-8d1b-da7d0d970928
-- title:
--   Alc: hw mem of lt
-- statement:
--   The Alc construction uses the hw mem of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HighestWeightVectorMemOfLtStableDualWeyl.lean#L23-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HighestWeightVectorMemOfLtStableDualWeyl.lean#L23-L57

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_65.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowDegDominatedOfMemDualWeylModuleStatement
import Definitions.hex_5f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceGlMatrixUnitPowHighestWeightModStatement
import Definitions.hex_6a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualWeylHighestWeightSpaceLineFieldStatement
import Definitions.hex_cd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqWeightsOfTraceEPowerHighestWeightValueEqStatement
import Definitions.hex_0d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDominantHighestVectorOfLtStableStatement
import Definitions.hex_d1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationOperatorsRelationsDivPowBaseChangStatement
import Definitions.hex_71.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationOperatorsActionOnRowWeightStatement
import Definitions.hex_2c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceRowOperatorPowerDualWeylFieldSmulStatement
import Definitions.hex_a0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HighestWeightVectorMemOfLtStableDualWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
open GlobalTheory GlobalTheory.Alc

theorem GlobalTheory.Alc.hw_mem_of_lt : ∀ (p : ℕ), p.Prime → ∀ (k : Type) [Field k] [CharP k p] (N : ℕ) (ν : Fin N → ℕ), Antitone ν → (∀ h : 0 < N, ν ⟨N - 1, by omega⟩ = 0 ∧ ν ⟨0, h⟩ + (N - 1) ≤ p) → ∀ M M' : Submodule k (MvPolynomial (Fin N × Fin N) k), Good M → Good M' → M < M' → M' ≤ dualWeyl k N N ν → hw k le_rfl ν ∈ M' ∧ hw k le_rfl ν ∉ M := by sorry
