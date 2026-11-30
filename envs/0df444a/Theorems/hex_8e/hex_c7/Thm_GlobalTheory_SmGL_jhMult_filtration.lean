-- Prove2me | Theorems.hex_8e.hex_c7.Thm_GlobalTheory_SmGL_jhMult_filtration
-- name    : GlobalTheory.SmGL.jhMult_filtration
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:20:15.403108+00:00
-- url     : https://prove2.me/theorems/8ec756f3-c6ea-51de-b627-e2277eeb86cc
-- title:
--   Sm GL: jh Mult filtration
-- statement:
--   The Sm GL construction uses the jh Mult filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NontrivialOfIrreducible.lean#L129-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NontrivialOfIrreducible.lean#L129-L150

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.JHMult
open GlobalTheory GlobalTheory.SmGL
variable {F G V W U : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]

theorem GlobalTheory.SmGL.jhMult_filtration {σ : Representation F G W} (hσ : σ.IsIrreducible) {ρ : Representation F G V}
    {N : ℕ} (S : Fin (N + 1) → Subrepresentation ρ) (hS : Monotone S) (h0 : S 0 = ⊥)
    (h1 : S (Fin.last N) = ⊤) :
    jhMult σ ρ = ∑ t : Fin N, jhMult σ (subQuot (S t.succ) (S t.castSucc)) := by sorry
