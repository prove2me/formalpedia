-- Prove2me | Theorems.hex_85.hex_bd.Thm_GlobalTheory_CongL_overPl_unique
-- name    : GlobalTheory.CongL.overPl_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:13:10.069462+00:00
-- url     : https://prove2.me/theorems/85bd31d8-21a8-5e0f-8b7c-77dbbecf4df6
-- title:
--   Cong L: over Pl unique
-- statement:
--   The Cong L construction uses the over Pl unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LimWUOfSeeds.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LimWUOfSeeds.lean#L22-L37

import Mathlib
import Definitions.hex_0b.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CuspFormLimitTwoPlaces
import Definitions.hex_55.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LatticeDataThicknessBound
import Definitions.hex_33.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ApartAllEmpty
import Definitions.hex_77.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MatchOfMatchOffTEmpty
import Definitions.hex_48.hex_7c.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_HasLevel
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_a7.hex_a5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ArthurClozelStrongTC_7c0088e0946a8312
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_e7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgebraicWeightOfAutomorphicDefiniteUnitar
import Definitions.hex_64.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AutomorphicLevelAwayNonsplit
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlowUpFibreSemilocal
import Definitions.hex_1a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LimWUOfSeeds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.Published GlobalTheory.AboveL GlobalTheory.CongL
open GlobalTheory GlobalTheory.CongL

theorem GlobalTheory.CongL.overPl_unique {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (τ : E →+* ℂ)
    {w u : HeightOneSpectrum (𝓞 E)} (hw : OverPl ι τ w) (hu : OverPl ι τ u) : u = w := by sorry
