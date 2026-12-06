-- Prove2me | Theorems.hex_a3.hex_43.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_upper_of_veryAmple_73db2a5548eb
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_upper_of_veryAmple_73db2a5548eb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:04:42.059095+00:00
-- url     : https://prove2.me/theorems/a3433155-bfd9-5409-9ab1-879e4879a40d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Nef Volume upper of very Ample 73db2a5548eb: P2 M Global Theory Companion Theory Hypotheses  Nef Volume upper of very Ample 73db2a5548eb
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Nef Volume upper of very Ample 73db2a5548eb construction uses the P2 M Global Theory Companion Theory Hypotheses  Nef Volume upper of very Ample 73db2a5548eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TendstoFinrankVeryAmple.lean#L358-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TendstoFinrankVeryAmple.lean#L358-L401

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
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_upper_of_veryAmple_73db2a5548eb {y : (Σ k, ι k) → Ω} (hnz : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) {d : ℕ} {a : K → ℤ}
    (hd : FieldNumbers.relDim (mIdealOver F y) = ((d + 1 : ℕ) : WithBot (WithTop ℤ)))
    (hfd : ∀ b, FiniteDimensional F (secOver F y b)) {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hva : VeryAmple F (Kleiman.SectionsOverLocalization.segreJoin y)
      ((p • pullDeg (K₁ := Unit) a) + (m : ℤ) • baseDeg (Sum.inl () : Unit ⊕ K))) :
    ∀ ε > 0, ∀ᶠ τ : ℕ in atTop,
      (Module.finrank F (secOver F y ((τ : ℤ) • a)) : ℝ) / (τ : ℝ) ^ (d + 1) ≤
        (NumbersDVR.intNum F (mIdealOver F (Kleiman.SectionsOverLocalization.segreJoin y))
            (fun _ : Fin (d + 1) => (p • pullDeg (K₁ := Unit) a) + (m : ℤ) • baseDeg (Sum.inl () : Unit ⊕ K)) : ℝ) /
          ((d + 1).factorial : ℝ) / (p : ℝ) ^ (d + 1) + ε := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«NefVolume».«upper_of_veryAmple» := P2M_GlobalTheory_CompanionTheory_Hypotheses__NefVolume_upper_of_veryAmple_73db2a5548eb
