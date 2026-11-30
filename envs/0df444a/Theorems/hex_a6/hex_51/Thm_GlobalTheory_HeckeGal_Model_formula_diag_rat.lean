-- Prove2me | Theorems.hex_a6.hex_51.Thm_GlobalTheory_HeckeGal_Model_formula_diag_rat
-- name    : GlobalTheory.HeckeGal.Model.formula_diag_rat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:30:05.598385+00:00
-- url     : https://prove2.me/theorems/a651a99a-d9c8-5dc5-b12a-cc0ffc0f7d73
-- title:
--   Model: formula diag rat
-- statement:
--   The Model construction uses the formula diag rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AbsPowOneNotIsAlgRat.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AbsPowOneNotIsAlgRat.lean#L117-L120

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory GlobalTheory.HeckeGal GlobalTheory.HeckeGal.Model
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.HeckeGal.Model.formula_diag_rat {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (χ : HChar ℚ) (n : (ℚ →+* ℂ) → ℤ) (k : ℚˣ) :
    ι.symm (((χ.1 (diagUnits ℚ k) : ℂˣ) : ℂ) * (infPow n (diagUnits ℚ k))⁻¹) * lPow ι n (diagUnits ℚ k) = 1 := by sorry
