-- Prove2me | Theorems.hex_a5.hex_b8.Thm_GlobalTheory_LocM_FJ_CuspRec_exists_equiv
-- name    : GlobalTheory.LocM.FJ.CuspRec.exists_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T21:13:10.676008+00:00
-- url     : https://prove2.me/theorems/a5b8aaa1-2655-5a9a-90aa-455256b036d7
-- title:
--   Cusp Rec: exists equiv
-- statement:
--   The Cusp Rec construction uses the exists equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CoefSetNonemptyOfNonneg.lean#L352-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CoefSetNonemptyOfNonneg.lean#L352-L355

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
import Theorems.hex_ef.hex_29.Thm_GlobalTheory_Ex_AbPartIso_exists_equiv
import Theorems.hex_27.hex_de.Thm_GlobalTheory_FamAlg_exists_equiv
import Theorems.hex_21.hex_81.Thm_GlobalTheory_MatchRigid_exists_equiv
import Theorems.hex_cc.hex_d3.Thm_GlobalTheory_OneBasis_Bridge_exists_equiv
import Theorems.hex_e1.hex_8e.Thm_GlobalTheory_PerGam_exists_equiv
import Theorems.hex_0b.hex_4d.Thm_GlobalTheory_PowSections_exists_equiv
import Theorems.hex_6f.hex_31.Thm_GlobalTheory_RigidGeneric_exists_equiv
import Theorems.hex_30.hex_70.Thm_GlobalTheory_SS_ModelPoints_exists_equiv
import Theorems.hex_23.hex_43.Thm_GlobalTheory_SecMove_exists_equiv
import Theorems.hex_d1.hex_01.Thm_GlobalTheory_SectionAut_exists_equiv
import Theorems.hex_95.hex_e6.Thm_GlobalTheory_ThetaAct_exists_equiv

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
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
variable {Z : Mdl Y i₀} {F : DVF p} (t : CuspOn Z F)
variable {e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ} {M : Z.X.Modules} (T : GrTriv Z e M) (f : Γ(M, Z.genO))

theorem GlobalTheory.LocM.FJ.CuspRec.exists_equiv : ∃ ε : (CuspRec.of t).cusp.Forms ≃ₗ[ℤ] t.Forms,
    (∀ γ, ε γ ∈ t.Dir ↔ γ ∈ (CuspRec.of t).cusp.Dir) ∧ ∀ γ x v, IsArc t (ε γ) x v ↔ IsArc (CuspRec.of t).cusp γ x v := by sorry
