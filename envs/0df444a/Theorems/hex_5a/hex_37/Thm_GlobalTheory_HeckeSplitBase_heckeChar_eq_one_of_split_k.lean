-- Prove2me | Theorems.hex_5a.hex_37.Thm_GlobalTheory_HeckeSplitBase_heckeChar_eq_one_of_split_k
-- name    : GlobalTheory.HeckeSplitBase.heckeChar_eq_one_of_split_k
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:31:23.062331+00:00
-- url     : https://prove2.me/theorems/5a37fa09-3a54-5e9b-8cbd-a3ef72c9a7fe
-- title:
--   Hecke Split Base: hecke Char eq one of split k
-- statement:
--   The Hecke Split Base construction uses the hecke Char eq one of split k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/HeckeCharEqOneOfSplitK.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/HeckeCharEqOneOfSplitK.lean#L14-L19

import Definitions.hex_30.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharEqOneOfTrivialOverSplitPlacesCm
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_eb.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_HeckeCharEqOneOfSplitK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitBase

theorem GlobalTheory.HeckeSplitBase.heckeChar_eq_one_of_split_k : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    _root_.UpperTheory.TP.W.GoodK σ B → ∀ ν : (AF F ⊗[F] E)ˣ →* Circle, IsHeckeCharF ν →
      (∀ e, IsSplitIdemF σ e → ∀ x : (AF F ⊗[F] E)ˣ, (e + cAF σ e) * ((x : AF F ⊗[F] E) - 1) = (x : AF F ⊗[F] E) - 1 →
        ν x = 1) → ∀ x, ν x = 1 := by sorry
