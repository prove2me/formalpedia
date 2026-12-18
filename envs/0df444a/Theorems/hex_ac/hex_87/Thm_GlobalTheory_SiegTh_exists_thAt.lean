-- Prove2me | Theorems.hex_ac.hex_87.Thm_GlobalTheory_SiegTh_exists_thAt
-- name    : GlobalTheory.SiegTh.exists_thAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:45:25.55243+00:00
-- url     : https://prove2.me/theorems/ac87764c-1b6a-5090-a2fc-788c8d9d7abd
-- title:
--   Sieg Th: exists th At
-- statement:
--   The Sieg Th construction uses the exists th At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaMapEighthPowerSiegelModuli.lean#L66-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaMapEighthPowerSiegelModuli.lean#L66-L80

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_fe.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelModuliIntegralNormalLocallyNoetherianStatement
import Definitions.hex_73.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNhdThetaMapOnNormalCharZeroAffineStatement
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaConstantListAlgClosedStatement
import Definitions.hex_e8.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveHomogeneousCoordsFieldDetermineDescend
import Definitions.hex_34.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarisedFibreExistsGeneratorStable
import Definitions.hex_6c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueProjectiveSpaceMapsOfAgreeGeometricPoints
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_7e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolFibOfPoint
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenRingIsDomainNoetherianIntegrallyClosed
import Definitions.hex_a2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SFamCharZeroAffineOpen
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaMapEighthPowerSiegelModuli
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SiegTh

theorem GlobalTheory.SiegTh.exists_thAt : ∀ (g n : ℕ), 1 ≤ g → 3 ≤ n → Odd n → ∀ (F : SFam g n (zetaAway n)) (W : Matrix (Fin 8) (Fin 8) ℤ), IsE8 W → ∀ (P : PolAV F.X) (rig : LB.Gen (P.L.pull (eSec P.A))) (m : ℕ), P.g = 8 * g → GlobalTheory.Poinc.SharpOver F W P (𝟙 F.X) → rig.IsGen → Odd m → 3 ≤ m → IsUnit (m : cycAway n) → ∃ (N : ℕ) (f : F.X ⟶ PSpace (cycAway n) N), ThAt F W P rig m f := by sorry
