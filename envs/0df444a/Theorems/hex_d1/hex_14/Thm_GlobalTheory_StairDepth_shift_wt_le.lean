-- Prove2me | Theorems.hex_d1.hex_14.Thm_GlobalTheory_StairDepth_shift_wt_le
-- name    : GlobalTheory.StairDepth.shift_wt_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:38:25.908509+00:00
-- url     : https://prove2.me/theorems/d1140d0f-d246-5222-ab4f-47c2f6a4f23e
-- title:
--   Stair Depth: shift wt le
-- statement:
--   The Stair Depth construction uses the shift wt le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StairDepth.lean#L212-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StairDepth.lean#L212-L248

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

theorem GlobalTheory.StairDepth.shift_wt_le {ϖ : kˣ} (hϖ : IsUnif ϖ) (e : ℕ) (x : ColArgs G) (y : RowArgs G) (u : Vars G) (j₀ : Fin (G.m - 1))
    (hj₀ : (j₀ : ℕ) + 2 = G.m) (q : ℕ) {t s₀ : k} (ht : valuation k t ≤ valuation k s₀)
    {c : Edge} (hc : c ∈ oppositePath G.m) (r : Fin (G.rank c.tgt)) (s : Fin (G.rank c.src)) :
    valuation k ((wt G ϖ e c.tgt r : k) * (fill hs x y (u + FlatLast.shiftVar j₀ q t) - fill hs x y u) c r s *
      ((wt G ϖ e c.src s)⁻¹ : kˣ)) ≤ valuation k s₀ := by sorry
