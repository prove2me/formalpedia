-- Prove2me | Theorems.hex_5e.hex_37.Thm_GlobalTheory_HeckeGal_Model_infPow_diag_rat
-- name    : GlobalTheory.HeckeGal.Model.infPow_diag_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:59:11.886552+00:00
-- url     : https://prove2.me/theorems/5e376b99-e851-5b26-9e2e-3355bdb7e482
-- title:
--   Model: inf Pow diag rat
-- statement:
--   The Model construction uses the inf Pow diag rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AbsPowOneNotIsAlgRat.lean#L67-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AbsPowOneNotIsAlgRat.lean#L67-L86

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

theorem GlobalTheory.HeckeGal.Model.infPow_diag_rat (n : (ℚ →+* ℂ) → ℤ) (k : ℚˣ) :
    infPow n (diagUnits ℚ k) = ((k : ℚ) : ℂ) ^ n (Rat.castHom ℂ) := by sorry
