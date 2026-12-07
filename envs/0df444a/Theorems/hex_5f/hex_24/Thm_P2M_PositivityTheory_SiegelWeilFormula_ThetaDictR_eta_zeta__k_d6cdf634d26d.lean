-- Prove2me | Theorems.hex_5f.hex_24.Thm_P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_eta_zeta__k_d6cdf634d26d
-- name    : P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_eta_zeta__k_d6cdf634d26d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:04:53.613432+00:00
-- url     : https://prove2.me/theorems/5f24e1d1-2859-5d22-a200-60633f527412
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Theta Dict R eta zeta  k d6cdf634d26d: P2 M Positivity Theory Siegel Weil Formula Theta Dict R eta zeta  k d6cdf634d26d
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Theta Dict R eta zeta  k d6cdf634d26d construction uses the P2 M Positivity Theory Siegel Weil Formula Theta Dict R eta zeta  k d6cdf634d26d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilThetadictFrames.lean#L86-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilThetadictFrames.lean#L86-L102

import Definitions.hex_74.hex_b7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_Frames
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_34.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilThetadictFrames
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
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

theorem P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_eta_zeta__k_d6cdf634d26d {d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ} (R : _root_.PositivityTheory.SiegelWeilFormula.RD_k d) {η : E} (hη : η ≠ 0) (herm : ∀ i j, σ (η * d.A.J j i) = η * d.A.J i j) :
    (σ η = η ∧ R.ζ = 1) ∨ (σ η = -η ∧ R.ζ = Complex.I) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«ThetaDictR».«eta_zeta'_k» := P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_eta_zeta__k_d6cdf634d26d
