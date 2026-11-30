-- Prove2me | Theorems.hex_9a.hex_84.Thm_GlobalTheory_TheRec_RecUnique_isTheRec
-- name    : GlobalTheory.TheRec.RecUnique.isTheRec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:17:09.641138+00:00
-- url     : https://prove2.me/theorems/9a84886d-6719-56c9-b99b-d7dce0089e4a
-- title:
--   Rec Unique: is The Rec
-- statement:
--   The Rec Unique construction uses the is The Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsTheRecOfIsRec.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsTheRecOfIsRec.lean#L23-L25

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_13.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTheRecOfIsRec
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TheRec
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.TheRec.RecUnique.isTheRec (H : RecUnique) {h : IsPlaceOver A w} {rc : IrrGL (w.adicCompletion E) → WD h}
    (hrc : IsRecLit h rc) : IsTheRec h rc := by sorry
