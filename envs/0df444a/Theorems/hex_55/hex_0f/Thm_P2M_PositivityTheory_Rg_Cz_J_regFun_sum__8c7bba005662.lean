-- Prove2me | Theorems.hex_55.hex_0f.Thm_P2M_PositivityTheory_Rg_Cz_J_regFun_sum__8c7bba005662
-- name    : P2M_PositivityTheory_Rg_Cz_J_regFun_sum__8c7bba005662
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:00.966195+00:00
-- url     : https://prove2.me/theorems/550fa03a-b292-5ca2-a928-3c8d038b8fdd
-- title:
--   P2 M Positivity Theory Rg Cz J reg Fun sum  8c7bba005662: P2 M Positivity Theory Rg Cz J reg Fun sum  8c7bba005662
-- statement:
--   The P2 M Positivity Theory Rg Cz J reg Fun sum  8c7bba005662 construction uses the P2 M Positivity Theory Rg Cz J reg Fun sum  8c7bba005662 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/DeterminantDerivative/BigRep.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/DeterminantDerivative/BigRep.lean#L37-L40

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_a5.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_ProductIdentities
import Definitions.hex_0e.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_DeterminantDerivative_BigRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem P2M_PositivityTheory_Rg_Cz_J_regFun_sum__8c7bba005662 {ι : Type} (u : Finset ι) (f : ι → GL (Fin a) (Cinf E) → ℂ) (h : ∀ i ∈ u, f i ∈ regFun E a) :
    (fun y => ∑ i ∈ u, f i y) ∈ regFun E a := by sorry

alias «PositivityTheory».«Rg».«Cz».«J».«regFun_sum'» := P2M_PositivityTheory_Rg_Cz_J_regFun_sum__8c7bba005662
