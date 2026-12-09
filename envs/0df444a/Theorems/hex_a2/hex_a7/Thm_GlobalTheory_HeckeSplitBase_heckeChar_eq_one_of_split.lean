-- Prove2me | Theorems.hex_a2.hex_a7.Thm_GlobalTheory_HeckeSplitBase_heckeChar_eq_one_of_split
-- name    : GlobalTheory.HeckeSplitBase.heckeChar_eq_one_of_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:40:53.951418+00:00
-- url     : https://prove2.me/theorems/a2a7ca65-a828-5f0c-8237-2fca2ec48d3b
-- title:
--   Hecke Split Base: hecke Char eq one of split
-- statement:
--   The Hecke Split Base construction uses the hecke Char eq one of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryHeckeCharEqOneOfTrivialOverSplitPlacesCm.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryHeckeCharEqOneOfTrivialOverSplitPlacesCm.lean#L14-L19

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_36.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharEqOneOfTrivialSplitPlacesCMStatement
import Definitions.hex_30.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharEqOneOfTrivialOverSplitPlacesCm
import Theorems.hex_e5.hex_7e.Thm_GlobalTheory_HeckeSplitGen_heckeChar_eq_one_of_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitBase

theorem GlobalTheory.HeckeSplitBase.heckeChar_eq_one_of_split : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ ν : (AF F ⊗[F] E)ˣ →* Circle, IsHeckeCharF ν →
      (∀ e, IsSplitIdemF σ e → ∀ x : (AF F ⊗[F] E)ˣ, (e + cAF σ e) * ((x : AF F ⊗[F] E) - 1) = (x : AF F ⊗[F] E) - 1 →
        ν x = 1) → ∀ x, ν x = 1 := by sorry
