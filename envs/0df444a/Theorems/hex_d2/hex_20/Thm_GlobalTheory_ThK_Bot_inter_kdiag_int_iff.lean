-- Prove2me | Theorems.hex_d2.hex_20.Thm_GlobalTheory_ThK_Bot_inter_kdiag_int_iff
-- name    : GlobalTheory.ThK.Bot.inter_kdiag_int_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:45:28.690593+00:00
-- url     : https://prove2.me/theorems/d22024ce-fcb1-5953-b46e-7b70ac742e0a
-- title:
--   Bot: inter kdiag int iff
-- statement:
--   The Bot construction uses the inter kdiag int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionLatticeSupport.lean#L63-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionLatticeSupport.lean#L63-L88

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_07.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionLatticeSupport
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot

theorem GlobalTheory.ThK.Bot.inter_kdiag_int_iff : ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n d : ℕ),
    ∀ (ϖ : (Fv F v)ˣ), IsUnifV F v ϖ.1 → ∀ (e : Fin n → ℤ) (T : GL (Fin n) (Fv F v)), T.1 = Matrix.diagonal (fun i => ϖ.1 ^ e i) → ∀ k₁ ∈ KGL v n, ∀ k₂ ∈ KGL v n,
    ∀ T' : GL (Fin n) (Fv F v), T'.1 = Matrix.diagonal (fun i => ϖ.1 ^ max (e i) 0) → ∀ Y : Matrix (Fin n) (Fin d) (Fv F v),
      (∀ i j, (((k₁ * T')⁻¹).1 * Y) i j ∈ v.adicCompletionIntegers F) ↔
        (∀ i j, (((k₁ * T * k₂)⁻¹).1 * Y) i j ∈ v.adicCompletionIntegers F) ∧ ∀ i j, Y i j ∈ v.adicCompletionIntegers F := by sorry
