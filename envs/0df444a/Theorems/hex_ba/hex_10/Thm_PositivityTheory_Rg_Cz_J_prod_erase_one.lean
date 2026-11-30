-- Prove2me | Theorems.hex_ba.hex_10.Thm_PositivityTheory_Rg_Cz_J_prod_erase_one
-- name    : PositivityTheory.Rg.Cz.J.prod_erase_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:04.802262+00:00
-- url     : https://prove2.me/theorems/ba102ea0-11bd-5eab-99be-aa8e8a99b67c
-- title:
--   J: prod erase one
-- statement:
--   The J construction uses the prod erase one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/DeterminantDerivative/BigRep.lean#L84-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/DeterminantDerivative/BigRep.lean#L84-L93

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
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem PositivityTheory.Rg.Cz.J.prod_erase_one (lab : Q → (E →+* ℂ)) (I J : Q → Fin a) (p : Q) :
    ∏ q ∈ Finset.univ.erase p, coord (lab q) ((1 : Matrix (Fin a) (Fin a) (Cinf E)) (I q) (J q)) =
      if (∀ r, r ≠ p → I r = J r) then 1 else 0 := by sorry
