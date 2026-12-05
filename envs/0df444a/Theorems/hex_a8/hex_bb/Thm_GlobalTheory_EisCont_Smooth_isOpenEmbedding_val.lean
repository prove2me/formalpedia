-- Prove2me | Theorems.hex_a8.hex_bb.Thm_GlobalTheory_EisCont_Smooth_isOpenEmbedding_val
-- name    : GlobalTheory.EisCont.Smooth.isOpenEmbedding_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:47:16.194996+00:00
-- url     : https://prove2.me/theorems/a8bb792d-5ce3-5513-aecf-a58630b2e699
-- title:
--   Smooth: is Open Embedding val
-- statement:
--   The Smooth construction uses the is Open Embedding val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InducedSectionSmooth.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InducedSectionSmooth.lean#L21-L23

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_22.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyOnto
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionSmooth
import Theorems.hex_5c.hex_c0.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_Phi
import Theorems.hex_e5.hex_54.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_integral_comp
import Theorems.hex_6b.hex_41.Thm_CompanionTheory_D_gk_admitted_Gard_integral_mul_right_of_conj
import Theorems.hex_4d.hex_c3.Thm_CompanionTheory_D_gk_admitted_Gard_isCompact_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Set Filter GlobalTheory.Doubling GlobalTheory.EisCont
open CompanionTheory.D.gk.admitted.Gard (contDiff_integral_comp contDiff_Phi isCompact_mul_inv integral_mul_right_of_conj)
open scoped ContDiff NNReal
open GlobalTheory GlobalTheory.EisCont GlobalTheory.EisCont.Smooth
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.EisCont.Smooth.isOpenEmbedding_val (N : ℕ) : IsOpenEmbedding (Units.val : GL (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) := by sorry
