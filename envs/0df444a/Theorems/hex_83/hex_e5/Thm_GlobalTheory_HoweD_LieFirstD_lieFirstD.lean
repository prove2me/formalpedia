-- Prove2me | Theorems.hex_83.hex_e5.Thm_GlobalTheory_HoweD_LieFirstD_lieFirstD
-- name    : GlobalTheory.HoweD.LieFirstD.lieFirstD
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:51:35.037945+00:00
-- url     : https://prove2.me/theorems/83e5bfa6-79a4-5d5f-9508-1ce21e6444d2
-- title:
--   Lie First D: lie First D
-- statement:
--   The Lie First D construction uses the lie First D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstMemberLieActionFockPlusTrace.lean#L51-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstMemberLieActionFockPlusTrace.lean#L51-L82

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_11.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFirstOfLieSecond
import Definitions.hex_5e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweSplittingActsFockActionPlusTraceMultiplesStatement
import Definitions.hex_71.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstMemberLieActionFockPlusTrace
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open NumberField MeasureTheory MvPolynomial Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.RealLift GlobalTheory.HoweD
open GlobalTheory GlobalTheory.HoweD GlobalTheory.HoweD.LieFirstD

theorem GlobalTheory.HoweD.LieFirstD.lieFirstD : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (α β κ : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] (P Q R S : InfinitePlace F → ℕ)
    (ψ : AddChar (AF F) ℂ) (τ : ∀ w : InfinitePlace F, EmbOver E w) (JA : Matrix α α (AE F E)) (JB : Matrix β β (AE F E))
    (d : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ) (d' : Darboux (symp (R := AF F) (cA σ) (-1) JB JA) κ) (a b : ℂ)
    (A : ∀ w : InfinitePlace F, Matrix α (Ix (P w) (Q w)) ℂ) (C : ∀ w : InfinitePlace F, Matrix β (Ix (R w) (S w)) ℂ)
    (Φ : TensD F P Q R S →ₗ[ℂ] SInf F κ) (om : UG (cA σ) JA →* Module.End ℂ ((κ → AF F) → ℂ)),
    IsCMExt F E σ → IsStd ψ → FramedD τ JA JB a b A C → IsFockMapD ψ τ d A C Φ →
    (∀ x : Matrix α β (AE F E), d'.e xᵀ = d.e x) → IsUSplitting (adeleClass F) ψ d' (actB (cA σ)) om →
    ∃ c, ActsByD τ A om Φ (fun w => fockAct1 (P w) (Q w) (R w) (S w)) c := by sorry
