-- Prove2me | Theorems.hex_51.hex_c6.Thm_GlobalTheory_LocM_FJ_isFrame_id
-- name    : GlobalTheory.LocM.FJ.isFrame_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T22:48:37.980035+00:00
-- url     : https://prove2.me/theorems/51c69628-261c-5472-be77-27df09ca941f
-- title:
--   FJ: is Frame id
-- statement:
--   The FJ construction uses the is Frame id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CoefSetNonemptyOfNonneg.lean#L242-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CoefSetNonemptyOfNonneg.lean#L242-L250

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Definitions.hex_27.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUniqueIsVal
import Definitions.hex_63.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingIntO
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartExtensionHolds
import Definitions.hex_fa.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameMoveHolds
import Definitions.hex_72.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsUniqueH0Section
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcBasisBaseChange
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_dc.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefSetNonemptyOfNonneg
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.ArcQ (Wit LieImg ArcBasis)
open GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints (EpsPt IsLetters)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Type} [CommRing S] (t : SAB H (Sp S))

theorem GlobalTheory.LocM.FJ.isFrame_id {l : Level H} {c : Coeff l} (g : c.F →+* S) (u : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (epsR S ⟶ t.G))
    (h : ∀ τ, (∀ k, IsTangent (u τ k) ∧
        ∀ x : 𝓞 E, (u τ k ≫ t.act.act x).left = spMap (epsScaleR (g (embK c τ x))) ≫ (u τ k).left) ∧
      ∀ w : epsR S ⟶ t.G, IsTangent w → (∀ x : 𝓞 E, (w ≫ t.act.act x).left = spMap (epsScaleR (g (embK c τ x))) ≫ w.left) →
        ∃! cf : Fin (Dw.mult τ) → S, IsLieComb cf (u τ) w) :
    IsFrame (Dw := Dw) t g (𝟙 _) fun τ k => (u τ k).left := by sorry
