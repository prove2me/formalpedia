-- Prove2me | Theorems.hex_d9.hex_90.Thm_P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_zeta_of_sign__k_d39a4983fa5b
-- name    : P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_zeta_of_sign__k_d39a4983fa5b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:03:48.428338+00:00
-- url     : https://prove2.me/theorems/d990a8f5-f6f7-54e3-ae73-2b36ff6d6814
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Theta Dict R zeta of sign  k d39a4983fa5b: P2 M Positivity Theory Siegel Weil Formula Theta Dict R zeta of sign  k d39a4983fa5b
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Theta Dict R zeta of sign  k d39a4983fa5b construction uses the P2 M Positivity Theory Siegel Weil Formula Theta Dict R zeta of sign  k d39a4983fa5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilThetadictFrames.lean#L70-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilThetadictFrames.lean#L70-L85

import Definitions.hex_74.hex_b7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_Frames
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_34.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilThetadictFrames
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.ThetaDictR
open PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_zeta_of_sign__k_d39a4983fa5b {d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ} (R : _root_.PositivityTheory.SiegelWeilFormula.RD_k d) :
    (d.A.IsHerm σ d.B d.r d.s → R.ζ = 1) ∧ (d.A.IsSkew σ d.B d.r d.s → R.ζ = Complex.I) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«ThetaDictR».«zeta_of_sign'_k» := P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_zeta_of_sign__k_d39a4983fa5b
