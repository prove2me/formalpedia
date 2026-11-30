-- Prove2me | Theorems.hex_b3.hex_5c.Thm_GlobalTheory_TranslQuotient_comp_transl
-- name    : GlobalTheory.TranslQuotient.comp_transl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:39:43.687134+00:00
-- url     : https://prove2.me/theorems/b35c0851-5d3d-55e5-a822-58ad4544143c
-- title:
--   Transl Quotient: comp transl
-- statement:
--   The Transl Quotient construction uses the comp transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAbelianSchemeQuotientByFiniteTranslations.lean#L150-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAbelianSchemeQuotientByFiniteTranslations.lean#L150-L152

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
import Definitions.hex_af.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsGaloisCoverOfIsQProjOver
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_1d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuotientIsAbelianSchemeOfQuotientScheme
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_2b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperAndGeometricallyConnectedOfIsNilpotent
import Definitions.hex_d6.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyOfFinitePresentationOfCancelStatement
import Definitions.hex_49.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeQuotientByFiniteTranslations
import Theorems.hex_20.hex_77.Thm_P2M_UpperTheory_Reformulated_B_FiniteTypeDescent_main__3dbb7f300c14

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.TranslQuotient

theorem GlobalTheory.TranslQuotient.comp_transl {S : Scheme.{0}} {A W : Over S} [GrpObj A] (x : W ⟶ A) (h : 𝟙_ (Over S) ⟶ A) :
    x ≫ Hecke.transl h = x * (toUnit _ ≫ h) := by sorry
