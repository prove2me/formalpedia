-- Prove2me | Theorems.hex_86.hex_3a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_nefRR_succ_407f70ca2a02
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_nefRR_succ_407f70ca2a02
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:06:47.177439+00:00
-- url     : https://prove2.me/theorems/863a24d7-4da6-5f59-99e4-96d9f42b5414
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Nef Volume nef RR succ 407f70ca2a02: P2 M Global Theory Companion Theory Hypotheses  Nef Volume nef RR succ 407f70ca2a02
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Nef Volume nef RR succ 407f70ca2a02 construction uses the P2 M Global Theory Companion Theory Hypotheses  Nef Volume nef RR succ 407f70ca2a02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TendstoFinrankVeryAmple.lean#L671-L747
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TendstoFinrankVeryAmple.lean#L671-L747

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_90.hex_1b.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__ProjLineLimit_d0f80322312d4c63
import Definitions.hex_1b.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeLeSpanNorm
import Definitions.hex_7e.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeSpanTwistShift
import Definitions.hex_a2.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankChartLatQShiftLe
import Definitions.hex_d6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalChartLattice
import Definitions.hex_6d.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCoordNeZero
import Definitions.hex_b4.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanGenericPointSectionInput
import Definitions.hex_ce.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanInputNefAmpleSectionCount
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KTwins
import Definitions.hex_ed.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuaKodOf
import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiubOf
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_9b.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleEmbedSections
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_0e.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftSectionBound
import Definitions.hex_08.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftQuotientBound
import Definitions.hex_de.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneQuotientBound
import Definitions.hex_56.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDiagonalSectionDifference
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_23.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TendstoFinrankVeryAmple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (IsModelWithBase VeryAmple MultipleVeryAmple IsNef baseDeg pullDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_nefRR_succ_407f70ca2a02 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (d : ℕ) (a : K → ℤ) (hV : IsArithVar (mCoordIdeal y) (d + 1 + 1))
    (hB : Birational y) (hN : NefOnGenericDeg (mCoordIdeal y) a) :
    (∀ τ, FiniteDimensional ℚ (Submodule.span ℚ (chartLatNm y a τ : Set Ω))) ∧
      Tendsto (fun τ : ℕ => ((d + 1).factorial : ℝ) *
        (Module.finrank ℚ (Submodule.span ℚ (chartLatNm y a τ : Set Ω)) : ℝ) / (τ : ℝ) ^ (d + 1)) atTop
        (𝓝 (genDeg (mCoordIdeal y) (d + 1) a : ℝ)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«NefVolume».«nefRR_succ» := P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_nefRR_succ_407f70ca2a02
