-- Prove2me | Theorems.hex_7b.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_BT_LateralTheory_ringHom_ext_of_isFractionRing
-- name    : GlobalTheory.CompanionTheory.Ar.BT.LateralTheory.ringHom_ext_of_isFractionRing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:45:27.562949+00:00
-- url     : https://prove2.me/theorems/7b1ef2cc-d562-5873-ab94-93cbed1c080c
-- title:
--   Lateral Theory: ring Hom ext of is Fraction Ring
-- statement:
--   The Lateral Theory construction uses the ring Hom ext of is Fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFinitePartMulConstant.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFinitePartMulConstant.lean#L20-L33

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_6c.hex_48.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ProjectiveUnramifiedQuotient
import Definitions.hex_73.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HenselianQuasiFiniteFinitePartStatement
import Definitions.hex_3e.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFinOpenSubOfFiniteStatement
import Definitions.hex_8b.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemBtOrderIffBtSetStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_ce.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqBtOrderTopStatement
import Definitions.hex_21.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrderStatement
import Definitions.hex_98.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderTranslationInvariantStatement
import Definitions.hex_7e.hex_b4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfDiv
import Definitions.hex_04.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFinitePartMulConstant
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.LateralTheory

theorem GlobalTheory.CompanionTheory.Ar.BT.LateralTheory.ringHom_ext_of_isFractionRing {V K L : Type} [CommRing V] [IsDomain V] [Field K] [Field L] [Algebra V K]
    [IsFractionRing V K] (φ ψ : L →+* K) (θ : V →+* L) (h₁ : φ.comp θ = algebraMap V K)
    (h₂ : ψ.comp θ = algebraMap V K) : φ = ψ := by sorry
