-- Prove2me | Theorems.hex_bd.hex_b6.Thm_GlobalTheory_Poinc_Sep_Assembly_isCone_inst
-- name    : GlobalTheory.Poinc.Sep.Assembly.isCone_inst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T04:31:49.29827+00:00
-- url     : https://prove2.me/theorems/bdb64a6f-6359-5ca2-bf10-94082de0faa4
-- title:
--   Assembly: is Cone inst
-- statement:
--   The Assembly construction uses the is Cone inst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSeparationDataDefinedOverCentreField.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSeparationDataDefinedOverCentreField.lean#L46-L50

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_08.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionThetaValuesAbelianPartDefinedOverStatement
import Definitions.hex_dd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerThetaCoefficientEqConstMulMonomialStatement
import Definitions.hex_52.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkElementsApproxLeadingTermQuotientsStatement
import Definitions.hex_3c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareApproxValuesAtPointOfElementsStatement
import Definitions.hex_c8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFourierTermSystemRegularTraitsGivenChartStatement
import Definitions.hex_84.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModule
import Definitions.hex_8b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefMapIntOfPos
import Definitions.hex_06.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsConePullOfSurjective
import Definitions.hex_23.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonomialTauFirstCoordsOfUnitLastCoordsStatement
import Definitions.hex_67.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosMulExtendIntLinearFormStatement
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_2d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSeparationDataDefinedOverCentreField
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Assembly

theorem GlobalTheory.Poinc.Sep.Assembly.isCone_inst {φ : InvFun ℤ} {X : Type} [AddCommGroup X] (i1 i2 : Module ℤ X) [f1 : @Module.Finite ℤ X _ _ i1]
    [f2 : @Module.Finite ℤ X _ _ i2] {m : ℕ} (gm' : Fin m → @LinearMap.BilinForm ℤ _ X _ (AddCommGroup.toIntModule X))
    (h : @IsCone ℤ _ id φ X _ i1 f1 m gm') : @IsCone ℤ _ id φ X _ i2 f2 m gm' := by sorry
