-- Prove2me | Theorems.hex_c1.hex_f6.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_datOn
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.datOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T03:07:44.862266+00:00
-- url     : https://prove2.me/theorems/c1f6e019-c4f9-5f3d-8936-35eede1a654d
-- title:
--   KX: dat On
-- statement:
--   The KX construction uses the dat On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/BloVSummand.lean#L112-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/BloVSummand.lean#L112-L116

import Definitions.hex_d2.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_Blo
import Definitions.hex_71.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_BloAt
import Definitions.hex_04.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ParEx
import Definitions.hex_c7.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_BloVSummand
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum PositivityTheory.Rg.Fx UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.BW

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.datOn :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (S : Set (BW.Pl E)) (n : ℕ) (d : Dat S n), 2 ≤ d.len →
      ∃ b : Datum E n, ∀ Λ t, b.Pt S Λ t ↔ d.On Λ t := by sorry
