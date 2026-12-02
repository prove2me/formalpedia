-- Prove2me | Theorems.hex_ad.hex_fd.Thm_GlobalTheory_Ker_GaussKer_EFR_sub_right
-- name    : GlobalTheory.Ker.GaussKer.EFR_sub_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:26:01.501034+00:00
-- url     : https://prove2.me/theorems/adfd937a-5709-5816-96a1-f5bc565de8d2
-- title:
--   Gauss Ker: EFR sub right
-- statement:
--   The Gauss Ker construction uses the EFR sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/InnerProductTranslatedVacuaEqGaussianKernel.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/InnerProductTranslatedVacuaEqGaussianKernel.lean#L21-L23

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpaceStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatchStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_70.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaInnerProductEqRealTorusMeanStatement
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_85.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeanRealTorusNormalisedThetaMulConjStatement
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InnerProductTranslatedVacuaEqGaussianKernel
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.GaussKer

theorem GlobalTheory.Ker.GaussKer.EFR_sub_right {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ} (X : Data E r)
    (v a b : WR X n) : EFR X v (a - b) = EFR X v a - EFR X v b := by sorry
