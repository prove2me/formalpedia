-- Prove2me | Theorems.hex_4a.hex_89.Thm_GlobalTheory_CompanionTheory_FinDisc_ofReal_integral_sq
-- name    : GlobalTheory.CompanionTheory.FinDisc.ofReal_integral_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:54:17.40114+00:00
-- url     : https://prove2.me/theorems/4a893cf3-8009-5069-aa78-73f2243e4ae2
-- title:
--   Fin Disc: of Real integral sq
-- statement:
--   The Fin Disc construction uses the of Real integral sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelSumBoundUniform.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelSumBoundUniform.lean#L25-L31

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_74.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteInterCompact
import Definitions.hex_fc.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSumBoundUniform
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDisc

theorem GlobalTheory.CompanionTheory.FinDisc.ofReal_integral_sq {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ} (hf : MemLp f 2 ν) :
    ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂ν) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by sorry
