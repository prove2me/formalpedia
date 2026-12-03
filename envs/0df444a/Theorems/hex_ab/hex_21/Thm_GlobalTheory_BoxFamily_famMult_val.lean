-- Prove2me | Theorems.hex_ab.hex_21.Thm_GlobalTheory_BoxFamily_famMult_val
-- name    : GlobalTheory.BoxFamily.famMult_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:50:49.93778+00:00
-- url     : https://prove2.me/theorems/ab217c6a-7760-5331-b296-0ec087e268b7
-- title:
--   Box Family: fam Mult val
-- statement:
--   The Box Family construction uses the fam Mult val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsBoxPullGen.lean#L207-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsBoxPullGen.lean#L207-L215

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxFamily
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  (F : Type) [Field F] [Algebra (FractionRing R) F]
variable {Z : Scheme.{0}} {y : Z} {J : (Z ⟶ D.P.A.left) → D.P.L.ι} {J' : (Z ⟶ D'.P.A.left) → D'.P.L.ι}
  (hJ : Good D.P.L y J) (hJ' : Good D'.P.L y J')
include hJ hJ'
omit hJ'

theorem GlobalTheory.BoxFamily.famMult_val (k : ℕ) (mu α : D.X) (r : Z ⟶ (TF (R := R) F).left) :
    val (DegPre.famMult D F k mu α) r y J = val (D.psi mu) (r ≫ jFK (R := R) F) y J ^ k *
      (val (D.psi (mu + α)) (r ≫ jFK (R := R) F) y J * (val (D.psi mu) (r ≫ jFK (R := R) F) y J)⁻¹ *
        (val (D.psi α) (r ≫ jFK (R := R) F) y J)⁻¹ * (val D.rigK (r ≫ jFK (R := R) F) y J)⁻¹) *
      val D.rigK (r ≫ jFK (R := R) F) y J ^ k := by sorry
