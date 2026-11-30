-- Prove2me | Theorems.hex_8d.hex_38.Thm_GlobalTheory_Published_AutFinGL_Model_chi_mem_forms
-- name    : GlobalTheory.Published.AutFinGL.Model.chi_mem_forms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:58:48.021579+00:00
-- url     : https://prove2.me/theorems/8d38da8d-6fa6-509e-82e7-ae6ea62b45c1
-- title:
--   Model: chi mem forms
-- statement:
--   The Model construction uses the chi mem forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/FiniteRankZero.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/FiniteRankZero.lean#L50-L63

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

theorem GlobalTheory.Published.AutFinGL.Model.chi_mem_forms (χ : HChar E) :
    mulChi a χ (oneFn E a) ∈ forms (kerL a χ) (kRep a χ)
      (fun τ u => ∏ k : Fin a, (u + expo χ τ + (((a : ℂ) - 1) / 2 - (k : ℕ)))) := by sorry
