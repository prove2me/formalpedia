-- Prove2me | Theorems.hex_92.hex_9d.Thm_GlobalTheory_LocLanglands_GammaModel_arg_three_one
-- name    : GlobalTheory.LocLanglands.GammaModel.arg_three_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:44:54.420141+00:00
-- url     : https://prove2.me/theorems/929dbb03-89c7-5c5b-8983-211c879e763a
-- title:
--   Gamma Model: arg three one
-- statement:
--   The Gamma Model construction uses the arg three one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/HasPairGammaZeroIff.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/HasPairGammaZeroIff.lean#L48-L60

import Mathlib
import Definitions.hex_02.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSelfDualFor
import Definitions.hex_f6.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HasPairGammaZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.GammaModel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocLanglands.GammaModel.arg_three_one (g : GL (Fin 1) k) (x : Fin 1 → Fin 1 → k) :
    (emb₂ k (stdSum (rfl : 1 + (1 + 1) = 3)) (g, 1) * lowUnip rfl (padRow x) *
        emb₂ k (stdSum (rfl : 1 + (1 + 1) = 3)) (1, longElt (1 + 1) k)).val =
      !![g.val 0 0, 0, 0; x 0 0, 0, 1; 0, 1, 0] := by sorry
