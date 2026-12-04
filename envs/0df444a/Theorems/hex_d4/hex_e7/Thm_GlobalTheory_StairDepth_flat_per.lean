-- Prove2me | Theorems.hex_d4.hex_e7.Thm_GlobalTheory_StairDepth_flat_per
-- name    : GlobalTheory.StairDepth.flat_per
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:37:53.991148+00:00
-- url     : https://prove2.me/theorems/d4e7b477-548b-564b-9046-289b3729ccf7
-- title:
--   Stair Depth: flat per
-- statement:
--   The Stair Depth construction uses the flat per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StairDepth.lean#L283-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StairDepth.lean#L283-L298

import Mathlib
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_16.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorDependsBelowAndSmallTranslationInvaria
import Definitions.hex_60.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorVanishesUnlessLastRowBounded
import Definitions.hex_11.hex_8d.Def_Development_AutomorphicArithmetic_LocalEmbeddings_StairDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
open GlobalTheory GlobalTheory.StairDepth
variable {k : Type} [Field k] {G : Grid k}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (hs : 1 ≤ G.s)
variable [MeasurableSpace k] [BorelSpace k] (ψ : AddChar k Circle) (ν : Measure k)

theorem GlobalTheory.StairDepth.flat_per {ϖ : kˣ} {e : ℕ} {T : G.Args → ℂ} (hψ : HasConductor ψ 1) (hT : G.IsTensor ϖ e (oppositePath G.m) T)
    (keep : Bool) (x a : ColArgs G) (y b : RowArgs G)
    (ha : ∀ j, j < G.m → ∀ r s, valuation k (a j r s) ≤ valuation k ((ϖ ^ e : kˣ) : k))
    (hb : ∀ i, i < G.m → ∀ r s, valuation k (b i r s) ≤ valuation k ((ϖ ^ e : kˣ) : k)) :
    flatTensor hs ψ ν (moved G keep (dg G ϖ e) T) (x + a) (y + b) = flatTensor hs ψ ν (moved G keep (dg G ϖ e) T) x y := by sorry
