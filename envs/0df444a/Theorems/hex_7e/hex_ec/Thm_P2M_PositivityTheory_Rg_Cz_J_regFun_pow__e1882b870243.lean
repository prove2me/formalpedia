-- Prove2me | Theorems.hex_7e.hex_ec.Thm_P2M_PositivityTheory_Rg_Cz_J_regFun_pow__e1882b870243
-- name    : P2M_PositivityTheory_Rg_Cz_J_regFun_pow__e1882b870243
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:37:56.761217+00:00
-- url     : https://prove2.me/theorems/7eece425-04f7-5b54-925b-daf80f30da86
-- title:
--   P2 M Positivity Theory Rg Cz J reg Fun pow  e1882b870243: P2 M Positivity Theory Rg Cz J reg Fun pow  e1882b870243
-- statement:
--   The P2 M Positivity Theory Rg Cz J reg Fun pow  e1882b870243 construction uses the P2 M Positivity Theory Rg Cz J reg Fun pow  e1882b870243 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/DeterminantDerivative/BigRep.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/DeterminantDerivative/BigRep.lean#L45-L48

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_a5.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_ProductIdentities
import Definitions.hex_0e.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_DeterminantDerivative_BigRep
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem P2M_PositivityTheory_Rg_Cz_J_regFun_pow__e1882b870243 {f : GL (Fin a) (Cinf E) → ℂ} (hf : f ∈ regFun E a) (n : ℕ) :
    (fun y => f y ^ n) ∈ regFun E a := by sorry

alias «PositivityTheory».«Rg».«Cz».«J».«regFun_pow'» := P2M_PositivityTheory_Rg_Cz_J_regFun_pow__e1882b870243
