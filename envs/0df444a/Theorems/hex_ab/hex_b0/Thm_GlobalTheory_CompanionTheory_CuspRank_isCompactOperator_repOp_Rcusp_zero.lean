-- Prove2me | Theorems.hex_ab.hex_b0.Thm_GlobalTheory_CompanionTheory_CuspRank_isCompactOperator_repOp_Rcusp_zero
-- name    : GlobalTheory.CompanionTheory.CuspRank.isCompactOperator_repOp_Rcusp_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:36:52.164474+00:00
-- url     : https://prove2.me/theorems/abb01659-7ec9-5843-b501-c6a0be1f0d73
-- title:
--   Cusp Rank: is Compact Operator rep Op Rcusp zero
-- statement:
--   The Cusp Rank construction uses the is Compact Operator rep Op Rcusp zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactOperatorRepOpRcuspZero.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactOperatorRepOpRcuspZero.lean#L11-L17

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_1c.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactOperatorRepOpRcuspZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspRank

theorem GlobalTheory.CompanionTheory.CuspRank.isCompactOperator_repOp_Rcusp_zero (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
    (μ : Measure (GA E 0)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (f : GA E 0 → ℂ) :
    IsCompactOperator (repOp (Rcusp μ) μ f) := by sorry
