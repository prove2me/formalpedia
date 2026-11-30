-- Prove2me | Theorems.hex_b6.hex_b5.Thm_GlobalTheory_Published_AutFinGL_Model_isOpen_kerL
-- name    : GlobalTheory.Published.AutFinGL.Model.isOpen_kerL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:25:18.590655+00:00
-- url     : https://prove2.me/theorems/b6b56b37-3839-52e9-94a5-f8e3235b4e1f
-- title:
--   Model: is Open ker L
-- statement:
--   The Model construction uses the is Open ker L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/FiniteRankZero.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/FiniteRankZero.lean#L28-L28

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

theorem GlobalTheory.Published.AutFinGL.Model.isOpen_kerL (χ : HChar E) : IsOpen (kerL a χ : Set (GL (Fin a) (Af E))) := by sorry
