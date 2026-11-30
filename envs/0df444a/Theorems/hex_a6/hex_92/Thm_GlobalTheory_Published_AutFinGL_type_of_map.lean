-- Prove2me | Theorems.hex_a6.hex_92.Thm_GlobalTheory_Published_AutFinGL_type_of_map
-- name    : GlobalTheory.Published.AutFinGL.type_of_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:37:32.674135+00:00
-- url     : https://prove2.me/theorems/a6924dc0-5f64-537e-9e33-db48868e79d4
-- title:
--   Aut Fin GL: type of map
-- statement:
--   The Aut Fin GL construction uses the type of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ExistsSpanFormsNeBot.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ExistsSpanFormsNeBot.lean#L34-L38

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.AutFinGL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.Published.AutFinGL.type_of_map {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Kinf E a) W)
    (T : W →ₗ[ℂ] Sm E a) (hT : ∀ k w, T (ρ k w) = cptRep E a k (T w)) (w : W) (g : GA E a) :
    (fun k : Kinf E a => (cptRep E a k (T w)).1 g) ∈ AutFin.coeffSpan ρ := by sorry
