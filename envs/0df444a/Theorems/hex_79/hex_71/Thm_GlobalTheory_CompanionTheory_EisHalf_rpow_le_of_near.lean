-- Prove2me | Theorems.hex_79.hex_71.Thm_GlobalTheory_CompanionTheory_EisHalf_rpow_le_of_near
-- name    : GlobalTheory.CompanionTheory.EisHalf.rpow_le_of_near
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:42:00.205812+00:00
-- url     : https://prove2.me/theorems/7971fcae-eef2-5c48-b226-24c157b70746
-- title:
--   Eis Half: rpow le of near
-- statement:
--   The Eis Half construction uses the rpow le of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinVerticalBound.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinVerticalBound.lean#L60-L68

import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_85.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactStandardMaximalStatement
import Definitions.hex_18.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightContinuousPosStatement
import Definitions.hex_a9.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatSectionGrowthBoundStatement
import Definitions.hex_d9.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergentStatement
import Definitions.hex_e2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinVerticalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisHalf
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}

theorem GlobalTheory.CompanionTheory.EisHalf.rpow_le_of_near {A B : ℝ} (hA : 0 < A) (h1 : A / 2 ≤ B) (h2 : B ≤ 2 * A) (e : ℝ) : B ^ e ≤ 2 ^ |e| * A ^ e := by sorry
