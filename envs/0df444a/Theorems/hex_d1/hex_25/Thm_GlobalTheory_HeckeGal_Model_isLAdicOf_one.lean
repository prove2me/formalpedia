-- Prove2me | Theorems.hex_d1.hex_25.Thm_GlobalTheory_HeckeGal_Model_isLAdicOf_one
-- name    : GlobalTheory.HeckeGal.Model.isLAdicOf_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:39:47.538732+00:00
-- url     : https://prove2.me/theorems/d125018c-080e-547b-a258-f3cdddff2716
-- title:
--   Model: is LAdic Of one
-- statement:
--   The Model construction uses the is LAdic Of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AbsPowOneNotIsAlgRat.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AbsPowOneNotIsAlgRat.lean#L122-L126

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

theorem GlobalTheory.HeckeGal.Model.isLAdicOf_one {Ω : Type} [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime] (art : Ideles E →* Gab E Ω)
    (ι : Qbar l ≃+* ℂ) : IsLAdicOf art ι (1 : HChar E) 0 1 := by sorry
