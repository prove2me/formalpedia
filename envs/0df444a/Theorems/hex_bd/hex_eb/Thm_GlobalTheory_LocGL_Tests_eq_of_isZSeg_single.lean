-- Prove2me | Theorems.hex_bd.hex_eb.Thm_GlobalTheory_LocGL_Tests_eq_of_isZSeg_single
-- name    : GlobalTheory.LocGL.Tests.eq_of_isZSeg_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:13:02.978286+00:00
-- url     : https://prove2.me/theorems/bdeb47f3-a7d7-5945-be2c-1c7ae2313216
-- title:
--   Tests: eq of is ZSeg single
-- statement:
--   The Tests construction uses the eq of is ZSeg single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivProdIrrZero.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivProdIrrZero.lean#L48-L52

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

theorem GlobalTheory.LocGL.Tests.eq_of_isZSeg_single {ρ x : IrrGL k} (hρ : ρ.IsCusp) (h : IsZSeg (.single ρ hρ) x.rep) : x = ρ := by sorry
