-- Prove2me | Theorems.hex_ca.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_column_product_eq_monomial_mul_ioD
-- name    : Formalism.MainNotions.ColumnSystems.Pf.column_product_eq_monomial_mul_ioD
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:04:20.729885+00:00
-- url     : https://prove2.me/theorems/caad9c5d-9adf-5bc4-926f-cf57ae07ec5a
-- title:
--   Pf: column product eq monomial mul io D
-- statement:
--   The Pf construction uses the column product eq monomial mul io D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColumnWordMemPolynomialsOfDegree.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColumnWordMemPolynomialsOfDegree.lean#L28-L32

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

theorem Formalism.MainNotions.ColumnSystems.Pf.column_product_eq_monomial_mul_ioD (Cs : ∀ j, ColSys C0 CE1 CE2 X O w mu β L j (G j)) (j : Fin (numSeg X.TT)) :
    ∏ a, l2sC Cs j a = monomial (∑ a, (Cs j).pl a) 1 *
      ioD O C0 CE1 CE2 mu X β j (rename (chainEmb _ X.m _) (G j)) := by sorry
