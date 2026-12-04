-- Prove2me | Theorems.hex_6d.hex_66.Thm_GlobalTheory_FreeDedekindQuotient_bcEnd_comp
-- name    : GlobalTheory.FreeDedekindQuotient.bcEnd_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:01:19.199532+00:00
-- url     : https://prove2.me/theorems/6d66b9ef-0509-5689-8e9f-3de5efeb7d39
-- title:
--   Free Dedekind Quotient: bc End comp
-- statement:
--   The Free Dedekind Quotient construction uses the bc End comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeBaseChangeFreeOverLocalisationCoeffRing.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeBaseChangeFreeOverLocalisationCoeffRing.lean#L16-L22

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_f2.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeBaseChangeFreeOverLocalisationCoeffRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FreeDedekindQuotient
variable {A O : Type} [CommRing A] [CommRing O] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.FreeDedekindQuotient.bcEnd_comp (s : A →+* O) (e : (ι → A) →ₗ[A] (ι → A)) (r : ι → A) :
    bcEnd s e (s ∘ r) = s ∘ e r := by sorry
