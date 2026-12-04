-- Prove2me | Theorems.hex_bb.hex_a4.Thm_GlobalTheory_StairDepth_flat_last
-- name    : GlobalTheory.StairDepth.flat_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:38:39.608631+00:00
-- url     : https://prove2.me/theorems/bba41e0f-ebbb-55cc-9f82-98fe2303db4d
-- title:
--   Stair Depth: flat last
-- statement:
--   The Stair Depth construction uses the flat last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StairDepth.lean#L349-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StairDepth.lean#L349-L394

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

theorem GlobalTheory.StairDepth.flat_last [ν.IsAddHaarMeasure] {ϖ : kˣ} {e : ℕ} {T : G.Args → ℂ} (hϖ : IsUnif ϖ) (hψ : HasConductor ψ 1)
    (hT : G.IsTensor ϖ e (oppositePath G.m) T) (keep : Bool) (x : ColArgs G) (y : RowArgs G)
    (hF : flatTensor hs ψ ν (moved G keep (dg G ϖ e) T) x y ≠ 0) (j₀ : Fin (G.m - 1)) (hj₀ : (j₀ : ℕ) + 2 = G.m)
    (r : Fin (topRank G ((j₀ : ℕ) + 1))) :
    valuation k (x ((j₀ : ℕ) + 1) (topLast G ((j₀ : ℕ) + 1 + 1)) r) ≤ valuation k (((ϖ ^ e)⁻¹ : kˣ) : k) := by sorry
