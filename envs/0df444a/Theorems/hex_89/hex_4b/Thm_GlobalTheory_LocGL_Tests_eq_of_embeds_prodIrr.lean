-- Prove2me | Theorems.hex_89.hex_4b.Thm_GlobalTheory_LocGL_Tests_eq_of_embeds_prodIrr
-- name    : GlobalTheory.LocGL.Tests.eq_of_embeds_prodIrr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:13:06.045724+00:00
-- url     : https://prove2.me/theorems/894b0593-21c1-5cfd-a032-2f9b14b8cc93
-- title:
--   Tests: eq of embeds prod Irr
-- statement:
--   The Tests construction uses the eq of embeds prod Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivProdIrrZero.lean#L95-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivProdIrrZero.lean#L95-L100

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_ec.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivProdIrrZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.Tests
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.LocGL.Tests.eq_of_embeds_prodIrr {c : Fin 2 → kˣ →* ℂˣ} {ψ : kˣ →* ℂˣ} (hc : ∀ a, IsSmoothChar (c a)) {x : Fin 2 → IrrGL k}
    (hx : x = fun a => IrrGL.ofChar (c a) (hc a)) {hd : ∑ a, (x a).1 = 2}
    (h : Embeds (detRep (Fin 2) ψ) (prodIrr x hd)) : c 1 = c 0 * absPow k 1 := by sorry
