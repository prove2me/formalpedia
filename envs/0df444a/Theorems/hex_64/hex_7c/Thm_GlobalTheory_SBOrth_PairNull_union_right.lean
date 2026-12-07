-- Prove2me | Theorems.hex_64.hex_7c.Thm_GlobalTheory_SBOrth_PairNull_union_right
-- name    : GlobalTheory.SBOrth.PairNull.union_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:59.059588+00:00
-- url     : https://prove2.me/theorems/647c8dc4-e6e0-59dd-804e-0c090a009a07
-- title:
--   Pair Null: union right
-- statement:
--   The Pair Null construction uses the union right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantCharactersSeparate.lean#L37-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantCharactersSeparate.lean#L37-L52

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_b7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantCharactersSeparate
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
open GlobalTheory GlobalTheory.SBOrth
open Set Function
variable {Z : Type} [TopologicalSpace Z]

theorem GlobalTheory.SBOrth.PairNull.union_right {β : (Z → ℂ) → (Z → ℂ) → ℂ}
    (hadd2 : ∀ f ∈ SB Z, ∀ g ∈ SB Z, ∀ g' ∈ SB Z, β f (g + g') = β f g + β f g')
    {U V V' : Set Z} (hVc : IsClopen V) (h : PairNull β U V) (h' : PairNull β U V') :
    PairNull β U (V ∪ V') := by sorry
