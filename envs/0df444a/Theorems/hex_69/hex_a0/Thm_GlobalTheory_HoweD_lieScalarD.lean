-- Prove2me | Theorems.hex_69.hex_a0.Thm_GlobalTheory_HoweD_lieScalarD
-- name    : GlobalTheory.HoweD.lieScalarD
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:46:56.122967+00:00
-- url     : https://prove2.me/theorems/69a0ed22-3aef-5852-923e-eebff8c546ca
-- title:
--   Howe D: lie Scalar D
-- statement:
--   The Howe D construction uses the lie Scalar D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweSplittingActsFockActionPlusTraceMultiples.lean#L16-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweSplittingActsFockActionPlusTraceMultiples.lean#L16-L57

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_18.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieScalar
import Definitions.hex_c0.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivContinuousCharacterRealUnitaryOneParameterStatement
import Definitions.hex_d0.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenuineSplittingAdelicSchwartzPlaceSignatuStatement
import Definitions.hex_45.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSplittingsDifferByCharacterStatement
import Definitions.hex_e0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweSplittingActsFockActionPlusTraceMultiples
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD
open GlobalTheory GlobalTheory.HoweD

theorem GlobalTheory.HoweD.lieScalarD : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (α β κ : Type) [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] (P Q R S : InfinitePlace F → ℕ) (ψ : AddChar (AF F) ℂ)
    (τ : ∀ w : InfinitePlace F, EmbOver E w) (JA : Matrix α α (AE F E)) (JB : Matrix β β (AE F E))
    (d : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ) (a b : ℂ) (A : ∀ w : InfinitePlace F, Matrix α (Ix (P w) (Q w)) ℂ)
    (C : ∀ w : InfinitePlace F, Matrix β (Ix (R w) (S w)) ℂ) (Φ : TensD F P Q R S →ₗ[ℂ] SInf F κ)
    (om : UG (cA σ) JB →* Module.End ℂ ((κ → AF F) → ℂ)), IsCMExt F E σ → IsStd ψ →
    FramedD τ JA JB a b A C → IsFockMapD ψ τ d A C Φ → IsUSplitting (adeleClass F) ψ d (actB (cA σ)) om →
    ∃ c, ActsByD τ C om Φ (fun w => fockAct2 (P w) (Q w) (R w) (S w)) c := by sorry
