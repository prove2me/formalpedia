-- Prove2me | Theorems.hex_ca.hex_d1.Thm_GlobalTheory_CompanionTheory_CuspidalCompact_isCompactOperator_repOp_Rcusp
-- name    : GlobalTheory.CompanionTheory.CuspidalCompact.isCompactOperator_repOp_Rcusp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:47:09.248737+00:00
-- url     : https://prove2.me/theorems/cad1cdbb-49cf-5bba-ad33-9b97a53d4a20
-- title:
--   Cuspidal Compact: is Compact Operator rep Op Rcusp
-- statement:
--   The Cuspidal Compact construction uses the is Compact Operator rep Op Rcusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalConvolutionCompact.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalConvolutionCompact.lean#L13-L23

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_81.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactOperatorOfScaledIsometricIntertwiner
import Definitions.hex_1c.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactOperatorRepOpRcuspZero
import Definitions.hex_40.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalL2NormOneIsometryStatement
import Definitions.hex_ae.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionCompact
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspidalCompact

theorem GlobalTheory.CompanionTheory.CuspidalCompact.isCompactOperator_repOp_Rcusp (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
    (a : ℕ) (μ : Measure (GA E a)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (f : GA E a → ℂ)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    IsCompactOperator (repOp (Rcusp μ) μ f) := by sorry
