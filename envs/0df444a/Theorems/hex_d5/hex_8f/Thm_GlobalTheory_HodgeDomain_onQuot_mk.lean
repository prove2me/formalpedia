-- Prove2me | Theorems.hex_d5.hex_8f.Thm_GlobalTheory_HodgeDomain_onQuot_mk
-- name    : GlobalTheory.HodgeDomain.onQuot_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:25.661129+00:00
-- url     : https://prove2.me/theorems/d58f70e9-8fa5-5420-b1e1-893c45574f9b
-- title:
--   Hodge Domain: on Quot mk
-- statement:
--   The Hodge Domain construction uses the on Quot mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CurvNormNonneg.lean#L378-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CurvNormNonneg.lean#L378-L391

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeDomain
variable {ι : Type} [Fintype ι] {p q : ℕ}

theorem GlobalTheory.HodgeDomain.onQuot_mk {Γ : Subgroup (ι → GL (Fin p ⊕ Fin q) ℂ)} {f : Pt ι p q → ℝ}
    (hf : ∀ γ ∈ Γ, ∀ z ∈ DomI ι p q, f (moebI γ z) = f z) (z : DomI ι p q) :
    onQuot (Γ := Γ) f (Quot.mk _ z) = f z := by sorry
