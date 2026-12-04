-- Prove2me | Theorems.hex_53.hex_27.Thm_GlobalTheory_FreeDedekindQuotient_free_quot
-- name    : GlobalTheory.FreeDedekindQuotient.free_quot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:00:52.237972+00:00
-- url     : https://prove2.me/theorems/532796a1-bee8-5cd8-8a3f-5bb28d5e8d76
-- title:
--   Free Dedekind Quotient: free quot
-- statement:
--   The Free Dedekind Quotient construction uses the free quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeBaseChangeFreeOverLocalisationCoeffRing.lean#L24-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeBaseChangeFreeOverLocalisationCoeffRing.lean#L24-L49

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

theorem GlobalTheory.FreeDedekindQuotient.free_quot [IsDomain O] [IsPrincipalIdealRing O] (s : A →+* O) (N : Submodule A (ι → A))
    (e : (ι → A) →ₗ[A] (ι → A)) (he1 : ∀ x, e x ∈ N) (he2 : ∀ x ∈ N, e x = x) :
    Module.Free O ((ι → O) ⧸ Submodule.span O ((fun r => s ∘ r) '' (N : Set (ι → A)))) := by sorry
