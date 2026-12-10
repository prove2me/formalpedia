-- Prove2me | Theorems.hex_77.hex_39.Thm_GlobalTheory_SecJetLem_filt_le_of_smul
-- name    : GlobalTheory.SecJetLem.filt_le_of_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:17:36.816931+00:00
-- url     : https://prove2.me/theorems/77392be4-2b06-5cf8-af32-4d57242f9b49
-- title:
--   Sec Jet Lem: filt le of smul
-- statement:
--   The Sec Jet Lem construction uses the filt le of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondJetsMoretBailly.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondJetsMoretBailly.lean#L23-L29

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_a5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangentStatement
import Definitions.hex_66.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetValueTangentCombinationSmulStatement
import Definitions.hex_a4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedFibreLieBasisLiftStatement
import Definitions.hex_9f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedModelSectionNonvanishingStatement
import Definitions.hex_36.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFiltrationSectionCombinationStatement
import Definitions.hex_d8.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedFibreRigidModelJetsStatement
import Definitions.hex_6c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidModelSectionJetEvaluationStatement
import Definitions.hex_0e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionIndexCoveringStatement
import Definitions.hex_e9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexEmbeddingSectionPullback
import Definitions.hex_58.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedFibreHermitianRigidDataStatement
import Definitions.hex_84.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRankBoundSetupStatement
import Definitions.hex_91.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondJetsMoretBailly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SecJetLem
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop

theorem GlobalTheory.SecJetLem.filt_le_of_smul {K V : Type} [Field K] [AddCommGroup V] [Module K V] (J J' : ℕ → V →ₗ[K] K) (a : K)
    (hJ : ∀ k, J' k = a ^ k • J k) : ∀ i, filt J i ≤ filt J' i
  := by sorry
