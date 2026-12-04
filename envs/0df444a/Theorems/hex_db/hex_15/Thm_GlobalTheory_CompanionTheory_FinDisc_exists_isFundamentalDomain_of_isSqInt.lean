-- Prove2me | Theorems.hex_db.hex_15.Thm_GlobalTheory_CompanionTheory_FinDisc_exists_isFundamentalDomain_of_isSqInt
-- name    : GlobalTheory.CompanionTheory.FinDisc.exists_isFundamentalDomain_of_isSqInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:39:56.070483+00:00
-- url     : https://prove2.me/theorems/db153b0e-9547-55a1-b10a-c06b5d744bfc
-- title:
--   Fin Disc: exists is Fundamental Domain of is Sq Int
-- statement:
--   The Fin Disc construction uses the exists is Fundamental Domain of is Sq Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFundamentalDomainGL.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFundamentalDomainGL.lean#L15-L21

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_a4.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMeasurableIsFundamentalDomain
import Definitions.hex_f8.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFundamentalDomainGL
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

theorem GlobalTheory.CompanionTheory.FinDisc.exists_isFundamentalDomain_of_isSqInt :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) [MeasurableSpace (GA E N)] [BorelSpace (GA E N)]
      (μ : Measure (GA E N)) [μ.IsHaarMeasure] (φ : GA E N → ℂ), IsSqInt φ →
      ∃ F : Set (GA E N), IsFundamentalDomain (latticeGL E N) F μ := by sorry
