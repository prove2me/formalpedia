-- Prove2me | Theorems.hex_a9.hex_dd.Thm_GlobalTheory_HarmCoeff_intertwine
-- name    : GlobalTheory.HarmCoeff.intertwine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:57:10.353126+00:00
-- url     : https://prove2.me/theorems/a9dd4357-aaf0-5d4f-93e0-26565ce900da
-- title:
--   Harm Coeff: intertwine
-- statement:
--   The Harm Coeff construction uses the intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InnerExpJointHarmPos.lean#L51-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InnerExpJointHarmPos.lean#L51-L78

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionPowAnalyticVectorNormLeStatement
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_1a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSpectralPartsAnticommuteStatement
import Definitions.hex_9c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerFockOmegaActionAdjointLinesStatement
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeOmActKronBlockDiagonalLeStatement
import Definitions.hex_0f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockLoweringPartEqSubFockOperatorsStatement
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosOfPosMulInnerOnJointEigenvectorsStatement
import Definitions.hex_53.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnalyticOnNhdOrbitOfDerivSeqNormEq
import Definitions.hex_14.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerExpJointHarmPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.HarmCoeff
variable {V : Type} [AddCommGroup V] [Module ℂ V] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {ι : V →ₗ[ℂ] H} {u : ℝ → V →ₗ[ℂ] H} {A : Module.End ℂ V}

theorem GlobalTheory.HarmCoeff.intertwine (h0 : u 0 = ι) (han : ∀ P, AnalyticOnNhd ℝ (fun t => u t P) Set.univ)
    (hder : ∀ P t, HasDerivAt (fun t => u t P) (u t (A P)) t) (B B' : Module.End ℂ V) (μ : ℝ)
    (hB : A * B - B * A = (μ : ℂ) • B)
    (hadj : ∀ x y, inner ℂ (ι (B' x)) (ι y) = inner ℂ (ι x) (ι (B y))) (Q P : V) (t : ℝ) :
    inner ℂ (ι (B' Q)) (u t P) = (Real.exp (-μ * t) : ℂ) * inner ℂ (ι Q) (u t (B P)) := by sorry
