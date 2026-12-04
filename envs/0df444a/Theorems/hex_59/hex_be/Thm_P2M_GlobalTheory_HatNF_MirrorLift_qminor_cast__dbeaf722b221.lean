-- Prove2me | Theorems.hex_59.hex_be.Thm_P2M_GlobalTheory_HatNF_MirrorLift_qminor_cast__dbeaf722b221
-- name    : P2M_GlobalTheory_HatNF_MirrorLift_qminor_cast__dbeaf722b221
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:47.707478+00:00
-- url     : https://prove2.me/theorems/59be3ae9-98fb-5ca7-b52a-f12acca3cb03
-- title:
--   P2 M Global Theory Hat NF Mirror Lift qminor cast  dbeaf722b221: P2 M Global Theory Hat NF Mirror Lift qminor cast  dbeaf722b221
-- statement:
--   The P2 M Global Theory Hat NF Mirror Lift qminor cast  dbeaf722b221 construction uses the P2 M Global Theory Hat NF Mirror Lift qminor cast  dbeaf722b221 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolynomialLiftDualOperatorCombination.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolynomialLiftDualOperatorCombination.lean#L54-L57

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JdPolyOKPolynomialOperators
import Definitions.hex_b1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperatorStatement
import Definitions.hex_90.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliDetConjugateTopCoefficientStatement
import Definitions.hex_8b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AntisymProdEqSumQuantumMinorStatement
import Definitions.hex_53.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeibnizDetFrameMatrixMatrixUnitStatement
import Definitions.hex_93.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RightOperatorDualMemOfInfiniteStatement
import Definitions.hex_af.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDualMatrixFrameFvecStatement
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_61.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialLiftDualOperatorCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_GlobalTheory_HatNF_MirrorLift_qminor_cast__dbeaf722b221 {A : Type*} [Ring A] [Algebra ℂ A] {n n' t : ℕ} (h : n = n') (E : Fin n' → Fin n' → A)
    (a b : Fin t → Fin n) (u : ℂ) :
    qminor (fun a b => E (Fin.cast h a) (Fin.cast h b)) a b u = qminor E (Fin.cast h ∘ a) (Fin.cast h ∘ b) u := by sorry

alias «GlobalTheory».«HatNF».«MirrorLift».«qminor_cast'» := P2M_GlobalTheory_HatNF_MirrorLift_qminor_cast__dbeaf722b221
