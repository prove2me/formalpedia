-- Prove2me | Theorems.hex_d8.hex_27.Thm_GlobalTheory_Published_AutFinGL_Model_forms_zero_type
-- name    : GlobalTheory.Published.AutFinGL.Model.forms_zero_type
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:58:46.718183+00:00
-- url     : https://prove2.me/theorems/d8273ddf-f30a-51ea-8135-b5b6c7692ba3
-- title:
--   Model: forms zero type
-- statement:
--   The Model construction uses the forms zero type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/FiniteRankZero.lean#L68-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/FiniteRankZero.lean#L68-L78

import Mathlib
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_53.hex_bc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteRankZero_3e3ee63b7f423cb8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep Formalism.L2.Host
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AutFinGL GlobalTheory.Published.AutFinGL.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.Published.AutFinGL.Model.forms_zero_type {L : Subgroup (GL (Fin a) (Af E))} {W : Type} [AddCommGroup W] [Module ℂ W] [Subsingleton W]
    {ρ : Representation ℂ (Kinf E a) W} {c : (E →+* ℂ) → ℂ → ℂ} {φ : Sm E a} (h : φ ∈ forms L ρ c) : φ = 0 := by sorry
