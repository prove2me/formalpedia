-- Prove2me | Theorems.hex_76.hex_ed.Thm_GlobalTheory_ArcBaseChange_isPullTerm_baseChange
-- name    : GlobalTheory.ArcBaseChange.isPullTerm_baseChange
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:35:32.618232+00:00
-- url     : https://prove2.me/theorems/76eda632-3695-5e1a-8031-2ce530be0f84
-- title:
--   Arc Base Change: is Pull Term base Change
-- statement:
--   The Arc Base Change construction uses the is Pull Term base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TangentVectorsThetaSectionArcWitnessBaseChange.lean#L161-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TangentVectorsThetaSectionArcWitnessBaseChange.lean#L161-L180

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DescentPowerIsoEndomorphismAbelianPartUniformiza
import Definitions.hex_c2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorsThetaSectionArcWitnessBaseChange
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ArcBaseChange
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {D : Out.DegPre R} {D' : Out.DegPre R'}
  {B₀ B₀' : Scheme.{0}} {M₀ : LB B₀} {M₀' : LB B₀'} {φ : D.P.A.left ⟶ B₀} {φ' : D'.P.A.left ⟶ B₀'}
  {Φ : D'.P.A.left ⟶ D.P.A.left} {π : B₀' ⟶ B₀} {w : LB.Iso D.P.L (M₀.pull φ)} {wD : LB.Iso D'.P.L (D.P.L.pull Φ)}
  {wp : LB.Iso M₀' (M₀.pull π)} {w' : LB.Iso D'.P.L (M₀'.pull φ')} {th : M₀.Sec} {th' : M₀'.Sec}

theorem GlobalTheory.ArcBaseChange.isPullTerm_baseChange (hs : φ' ≫ π = Φ ≫ φ) (S : Sq w wD wp w') (hM₀ : M₀.IsLB) (hth : SRel wp th th')
    (hc : ∀ κ, D'.famφB 0 κ ≫ Φ = Φ ≫ D.famφB 0 κ) {t : D.SecB 1 0} {t' : D'.SecB 1 0}
    (ht : ∀ (Z : Scheme.{0}) (r : Z ⟶ D'.P.A.left) (z : Z) (p : Fin 4 → D.P.L.ι) (q : Fin 4 → D'.P.L.ι),
      (∀ κ, Φ (D'.famφB 0 κ (r z)) ∈ D.P.L.U (p κ)) → (∀ κ, D'.famφB 0 κ (r z) ∈ D'.P.L.U (q κ)) →
      gs (r ≫ Φ) z (LB.wchart D.P.L (D.famφB 0) p) (t.f p) =
        (∏ κ, gw wD (r ≫ D'.famφB 0 κ) z (p κ) (q κ) ^ Out.DegPre.famε 1 κ).val *
          gs r z (LB.wchart D'.P.L (D'.famφB 0) q) (t'.f q))
    (h : ThetaUnit.IsPullTerm D φ w th t) : ThetaUnit.IsPullTerm D' φ' w' th' t' := by sorry
