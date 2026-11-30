-- Prove2me | Theorems.hex_a5.hex_58.Thm_GlobalTheory_LocLanglands_GammaModel_hasPairGamma_zero_iff
-- name    : GlobalTheory.LocLanglands.GammaModel.hasPairGamma_zero_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:44:53.275134+00:00
-- url     : https://prove2.me/theorems/a558e875-7459-5c5e-837e-7ccb326ae285
-- title:
--   Gamma Model: has Pair Gamma zero iff
-- statement:
--   The Gamma Model construction uses the has Pair Gamma zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/HasPairGammaZeroIff.lean#L103-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/HasPairGammaZeroIff.lean#L103-L162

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
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

theorem GlobalTheory.LocLanglands.GammaModel.hasPairGamma_zero_iff {j : ℕ} {ψ : AddChar k Circle} {c : kˣ} (hψ : HasConductor ψ c)
    (π : Representation ℂ (GL (Fin (0 + (j + 1))) k) V) (hπ : IsGeneric ψ π) (e : ℂ) :
    HasPairGamma ψ π (detRep (Fin 0) 1) e ↔ e = 1 := by sorry
