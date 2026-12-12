-- Prove2me | Theorems.hex_66.hex_9d.Thm_Formalism_MainNotions_ColumnSystems_Pf_sym_family_eq_sigma_product
-- name    : Formalism.MainNotions.ColumnSystems.Pf.sym_family_eq_sigma_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:58:58.130045+00:00
-- url     : https://prove2.me/theorems/669d88fa-6f1c-5cc4-a9c5-66e4454524bc
-- title:
--   Pf: sym family eq sigma product
-- statement:
--   The Pf construction uses the sym family eq sigma product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColumnWordMemPolynomialsOfDegree.lean#L34-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColumnWordMemPolynomialsOfDegree.lean#L34-L50

import Definitions.hex_b7.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymFamilyWordEqHeadMulMonomial
import Definitions.hex_29.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnWordMemPolynomialsOfDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {β : GlobalTheory X} {L : LvDat C0 CE1 CE2 mu X β}
  {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)}

theorem Formalism.MainNotions.ColumnSystems.Pf.sym_family_eq_sigma_product (Cs : ∀ j, ColSys C0 CE1 CE2 X O w mu β L j (G j)) (j0 : Fin (numSeg X.TT)) (Std : MonH X)
    (hStd : (monomial Std (1 : KK O) : RHH O X) = ∏ j, L.stdPoly O j)
    (stdEq : Std = rig L (fun j => (Cs j).a0) j0 +
      ((∑ j, ∑ a, (Cs j).pl a) + ∑ a, multMk X β a • aMk C0 CE1 CE2 X a)) :
    l2sR O L (fun j => (Cs j).a0) j0 * ((∏ j, ∏ a, l2sC Cs j a) *
      ((∏ j, ∏ i, EhatT O X (l2x C0 CE1 CE2 mu X β j i) (l2P C0 CE1 CE2 mu X β j i) ^ L.lv j i) *
      ∏ a, (monomial (aMk C0 CE1 CE2 X a) (1 : KK O) : RHH O X) ^ multMk X β a)) =
      symFam (KK O) X.p C0 CE1 CE2 X β (fun j => L.word O j (G j)) := by sorry
