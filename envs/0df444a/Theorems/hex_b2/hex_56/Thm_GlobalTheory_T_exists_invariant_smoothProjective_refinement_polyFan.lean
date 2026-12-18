-- Prove2me | Theorems.hex_b2.hex_56.Thm_GlobalTheory_T_exists_invariant_smoothProjective_refinement_polyFan
-- name    : GlobalTheory.T.exists_invariant_smoothProjective_refinement_polyFan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:45:05.724992+00:00
-- url     : https://prove2.me/theorems/b2562488-fd0a-5a5e-9b3d-6a74e935608c
-- title:
--   T: exists invariant smooth Projective refinement poly Fan
-- statement:
--   The T construction uses the exists invariant smooth Projective refinement poly Fan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantSmoothProjectiveRefinementPolyFanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantSmoothProjectiveRefinementPolyFanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_44.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSmoothProjectiveRefinementPolyFan
import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_be.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSmoothProjectiveRefinementPolyFanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_invariant_smoothProjective_refinement_polyFan : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (ψ : InvFun (𝓞 E)), (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Dominates H.bar X) → IsPolyFan H.bar q ψ → IsTwInv H ψ → ∃ φ' : InvFun (𝓞 E), IsPolFan H.bar q φ' ∧ NoSelfInt H.bar q φ' ∧ IsTwInv H φ' ∧ ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Module.finrank (𝓞 E) X ≤ q → ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), IsCone H.bar φ' γ → ψ.LinearOn γ := by sorry
