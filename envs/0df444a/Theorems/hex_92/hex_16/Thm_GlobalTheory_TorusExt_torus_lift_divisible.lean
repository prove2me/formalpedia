-- Prove2me | Theorems.hex_92.hex_16.Thm_GlobalTheory_TorusExt_torus_lift_divisible
-- name    : GlobalTheory.TorusExt.torus_lift_divisible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:52:48.488346+00:00
-- url     : https://prove2.me/theorems/92164de5-128e-470f-ab59-8c0785530e54
-- title:
--   Torus Ext: torus lift divisible
-- statement:
--   The Torus Ext construction uses the torus lift divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowEqOfBaseChange.lean#L381-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowEqOfBaseChange.lean#L381-L399

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup

theorem GlobalTheory.TorusExt.torus_lift_divisible (hG : GlobalFnsSt) (hM : MulNSt) {R : Type} [CommRing R] [IsDomain R]
    (hR : IsNoetherianRing R ∨ PolBaseChangeSt) (D : DegPre R) (hB : D.TauBimult) (F : Type) [Field F] [IsAlgClosed F]
    [Algebra (FractionRing R) F] :
    ((∀ t : Multiplicative D.X →* Fˣ, ∃! g : GtPtF D F, IsTorusPtF g fun χ => t (Multiplicative.ofAdd χ)) ∧
      (∀ (g : GtPtF D F) (t t' : D.X → F), IsTorusPtF g t → IsTorusPtF g t' → t = t') ∧
      (∀ (g g' g'' : GtPtF D F) (t t' : D.X → F), IsTorusPtF g t → IsTorusPtF g' t' →
        (g.IsAdd g' g'' ↔ IsTorusPtF g'' (t * t'))) ∧
      (∀ g : GtPtF D F, g.b = DegPre.zeroF D F →
        ∃ t : Multiplicative D.X →* Fˣ, IsTorusPtF g fun χ => t (Multiplicative.ofAdd χ)) ∧
      ∀ (O : Type) [CommRing O] [StarRing O] [Module O D.X] (oa : D.OAct O) (a : O) (g g' : GtPtF D F) (t : D.X → F),
        IsTorusPtF g t → (GtAct oa a g g' ↔ IsTorusPtF g' fun χ => t (star a • χ))) ∧
    (∀ b : TF (R := R) F ⟶ D.P.A, ∃ g : GtPtF D F, g.b = b) ∧
    ∀ n : ℕ, n ≠ 0 → (∀ h : GtPtF D F, ∃ g, GtPtF.IsNsmul n g h) ∧ (∀ y : D.X, ∃ q : QkPt D F n, q.y = y) ∧
      ∀ b : TF (R := R) F ⟶ D.P.A, b ^ n = 1 → ∃ q : QkPt D F n, q.y = 0 ∧ q.g.b = b := by sorry
