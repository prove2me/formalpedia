-- Prove2me | Theorems.hex_71.hex_47.Thm_GlobalTheory_LocGL_Tests_eq_of_embeds
-- name    : GlobalTheory.LocGL.Tests.eq_of_embeds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:13:03.439887+00:00
-- url     : https://prove2.me/theorems/7147db38-f897-57ed-8ccb-65604ce50ec6
-- title:
--   Tests: eq of embeds
-- statement:
--   The Tests construction uses the eq of embeds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivProdIrrZero.lean#L54-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivProdIrrZero.lean#L54-L93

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

theorem GlobalTheory.LocGL.Tests.eq_of_embeds {e : (Σ _ : Fin 2, Fin 1) ≃ Fin 2} {χ : Fin 2 → kˣ →* ℂˣ} {ψ : kˣ →* ℂˣ}
    (h : Embeds (detRep (Fin 2) ψ) (multiProd e fun a => detRep (Fin 1) (χ a))) : χ 1 = χ 0 * absPow k 1 := by sorry
