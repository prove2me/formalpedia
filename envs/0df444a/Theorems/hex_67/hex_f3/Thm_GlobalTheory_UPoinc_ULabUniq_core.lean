-- Prove2me | Theorems.hex_67.hex_f3.Thm_GlobalTheory_UPoinc_ULabUniq_core
-- name    : GlobalTheory.UPoinc.ULabUniq.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:15:53.750589+00:00
-- url     : https://prove2.me/theorems/67f3559d-17af-5429-b099-86c818c34b9c
-- title:
--   ULab Uniq: core
-- statement:
--   The ULab Uniq construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodFormAutomorphismUnitaryLabellings.lean#L70-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodFormAutomorphismUnitaryLabellings.lean#L70-L133

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_eb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeIsoOfTwoPadicAlgClUniformisationsStatement
import Definitions.hex_0d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRechartingClassicalTraitSameGeometricFibrStatement
import Definitions.hex_ed.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedPointOverLabelPowRNEqOne
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_ee.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DeltaIsGreatest
import Definitions.hex_d4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodFormAutomorphismUnitaryLabellings
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_FamSiegel_core
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_JetSer_IntTrans_core
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SS_Dil_core
import Theorems.hex_23.hex_00.Thm_GlobalTheory_SS_FrobTorsion_core
import Theorems.hex_9b.hex_76.Thm_GlobalTheory_SS_LinCore_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_06.hex_ea.Thm_GlobalTheory_TorsFrameInt_core
import Theorems.hex_35.hex_be.Thm_GlobalTheory_UT_MixedConv_core
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_UU_SpecialPairing_core
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_UU_SymSec_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_4d.hex_0b.Thm_GlobalTheory_ZH_MulExtend_core
import Theorems.hex_c7.hex_1d.Thm_GlobalTheory_ZM_SymmCommutant_core
import Theorems.hex_9f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.ULabUniq
open MonObj

theorem GlobalTheory.UPoinc.ULabUniq.core : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), 1 ≤ Dw.p + Dw.q → ∀ (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (cf : Coeff l) (C : UCompact Xo cf) (X : USetup C) (p : ℕ) [Fact p.Prime] (z : X.M.Z) (ct : UCTrait X p z) (yy yy' : X.S.Gam →+ ModN (X.S.r * X.S.N) ct.T.P.D.toPre.X), UIsLab X ct yy → UIsLab X ct yy' → ∃ κ : ct.T.P.D.toPre.X ≃+ ct.T.P.D.toPre.X, (∀ x, ct.T.be (κ x) (κ x) = ct.T.be x x) ∧ ∀ a ν, yy a = QuotientAddGroup.mk ν → yy' a = QuotientAddGroup.mk (κ ν) := by sorry
