-- Prove2me | Theorems.hex_9b.hex_87.Thm_UpperTheory_TP_RP_frames
-- name    : UpperTheory.TP.RP.frames
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:24.772482+00:00
-- url     : https://prove2.me/theorems/9b877c31-c6bc-5ae1-84e4-b3ab1d48ec0d
-- title:
--   RP: frames
-- statement:
--   The RP construction uses the frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/Frames.lean#L127-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/Frames.lean#L127-L166

import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_ba.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_RightSub
import Definitions.hex_90.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_Frames
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.RealLift UpperTheory.TP.RP
open UpperTheory.TP.RP.HermitianFrame

theorem UpperTheory.TP.RP.frames :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Base (maximalRealSubfield E) E) (n d : ℕ) (X : Spc (maximalRealSubfield E) E n)
      (W : Spc (maximalRealSubfield E) E d) (δ : E), X.IsHerm (UpperTheory.TP.cj E) B n 0 → W.IsSkew (UpperTheory.TP.cj E) B d 0 → X.J = 1 → W.J = δ • (1 : Matrix (Fin d) (Fin d) E) →
      ∃ (A : InfinitePlace (maximalRealSubfield E) → Matrix (Fin n) (Ix n 0) ℂ) (C : InfinitePlace (maximalRealSubfield E) → Matrix (Fin d) (Ix d 0) ℂ),
        Framed B.emb (incM (maximalRealSubfield E) X.J) (incM (maximalRealSubfield E) W.J) 1 Complex.I A C ∧ (∀ w, X.θ w * A w = A w * Jm n 0) ∧ (∀ w, W.θ w * C w = C w * Jm d 0) ∧
        (∀ w (g : Matrix (Fin n) (Fin n) ℂ) (Y : Mat n 0), g * A w = A w * NormedSpace.exp Y → ∀ a b, g a b = NormedSpace.exp Y (Sum.inl a) (Sum.inl b)) ∧
        ∀ w (g : Matrix (Fin d) (Fin d) ℂ) (Y : Mat d 0), g * C w = C w * NormedSpace.exp Y → ∀ a b, g a b = NormedSpace.exp Y (Sum.inl a) (Sum.inl b) := by sorry
