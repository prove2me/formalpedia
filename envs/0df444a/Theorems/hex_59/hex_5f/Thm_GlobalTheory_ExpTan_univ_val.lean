-- Prove2me | Theorems.hex_59.hex_5f.Thm_GlobalTheory_ExpTan_univ_val
-- name    : GlobalTheory.ExpTan.univ_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:37:59.050481+00:00
-- url     : https://prove2.me/theorems/595f2428-b093-5a52-8c0a-5a2e52e2bf18
-- title:
--   Exp Tan: univ val
-- statement:
--   The Exp Tan construction uses the univ val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusExtExponentialDerivativeBijectiveTangent.lean#L99-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusExtExponentialDerivativeBijectiveTangent.lean#L99-L111

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRepresents
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsDerivAtOfSurjective
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpTan
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HolHom GlobalTheory.TorusModel GlobalTheory.ArcQ
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T : Over (Sp R)}
variable {H : Over (Sp R)} [GrpObj H] {Φ : ∀ T, (T ⟶ H) ≃ GtPt D T}

theorem GlobalTheory.ExpTan.univ_val (hΦ : Represents Φ) {A : Type} [CommRing A] {s : Sp A ⟶ Sp R} (x : Over.mk s ⟶ H) :
    (Φ _ x).b.left = x.left ≫ (Φ H (𝟙 H)).b.left ∧ ∀ χ j,
      (⊤ ≤ LB.wchart D.P.L (DegPre.gtφT D _ (Φ _ x).b χ) j ↔
        ⊤ ≤ x.left ⁻¹ᵁ LB.wchart D.P.L (DegPre.gtφT D H (Φ H (𝟙 H)).b χ) j) ∧
      valR (A := A) (𝟙 _) (LB.wchart D.P.L (DegPre.gtφT D _ (Φ _ x).b χ) j) (((Φ _ x).s χ).s j).val =
        valR (A := A) x.left (LB.wchart D.P.L (DegPre.gtφT D H (Φ H (𝟙 H)).b χ) j) (((Φ H (𝟙 H)).s χ).s j).val := by sorry
