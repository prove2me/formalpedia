-- Prove2me | Theorems.hex_60.hex_0f.Thm_GlobalTheory_CompanionTheory_FinDisc_memLp_two_of_lintegral_ne_top
-- name    : GlobalTheory.CompanionTheory.FinDisc.memLp_two_of_lintegral_ne_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:54:00.288822+00:00
-- url     : https://prove2.me/theorems/600f4c04-7e91-5311-9fc8-dbe7ce9b6e1d
-- title:
--   Fin Disc: mem Lp two of lintegral ne top
-- statement:
--   The Fin Disc construction uses the mem Lp two of lintegral ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelSumBoundUniform.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelSumBoundUniform.lean#L14-L23

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_74.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteInterCompact
import Definitions.hex_fc.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSumBoundUniform
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.CompanionTheory.FinDisc.memLp_two_of_lintegral_ne_top {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ}
    (hm : AEStronglyMeasurable f ν) (hf : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν ≠ ⊤) : MemLp f 2 ν := by sorry
