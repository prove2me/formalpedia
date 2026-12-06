-- Prove2me | Theorems.hex_90.hex_41.Thm_GlobalTheory_ArcQ_FrAgree_zeroTerm_move
-- name    : GlobalTheory.ArcQ.FrAgree.zeroTerm_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:54:13.854802+00:00
-- url     : https://prove2.me/theorems/904138d9-bb90-571d-8319-1813e1279c4a
-- title:
--   Fr Agree: zero Term move
-- statement:
--   The Fr Agree construction uses the zero Term move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingThick.lean#L175-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingThick.lean#L175-L199

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingThick
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {B₀ : Scheme.{0}} {M₀ : LB B₀}

theorem GlobalTheory.ArcQ.FrAgree.zeroTerm_move {D D' : DegPre R} {Φ : D.P.A.left ⟶ D'.P.A.left} {φ' : D'.P.A.left ⟶ B₀}
    {w' : LB.Iso D'.P.L (M₀.pull φ')} {w₁ : LB.Iso D.P.L (D'.P.L.pull Φ)} {w : LB.Iso D.P.L (M₀.pull (Φ ≫ φ'))}
    (T : Tri w' w₁ w) (th : M₀.Sec) {α' : D'.X} (h0 : α' = 0) (hφ : ∀ κ, D.famφB 0 κ ≫ Φ = Φ ≫ D'.famφB α' κ)
    (s : D.SecB 1 0) (s' : D'.SecB 1 α')
    (hs : ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) (p : Fin 4 → D'.P.L.ι) (q : Fin 4 → D.P.L.ι),
      (∀ κ, Φ (D.famφB 0 κ (r z)) ∈ D'.P.L.U (p κ)) → (∀ κ, D.famφB 0 κ (r z) ∈ D.P.L.U (q κ)) →
      gs (r ≫ Φ) z (LB.wchart D'.P.L (D'.famφB α') p) (s'.f p) =
        (∏ κ, gw w₁ (r ≫ D.famφB 0 κ) z (p κ) (q κ) ^ DegPre.famε 1 κ).val *
          gs r z (LB.wchart D.P.L (D.famφB 0) q) (s.f q))
    (H : ZeroTerm D' w' th α' s') : ZeroTerm D w th 0 s := by sorry
