-- Prove2me | Theorems.hex_6d.hex_de.Thm_P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_isPlaces_thW__k_e6421d35ef42
-- name    : P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_isPlaces_thW__k_e6421d35ef42
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:12:20.801301+00:00
-- url     : https://prove2.me/theorems/6dde61b6-1708-5153-9d81-28e3257f1fdf
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Theta Dict R is Places th W  k e6421d35ef42: P2 M Positivity Theory Siegel Weil Formula Theta Dict R is Places th W  k e6421d35ef42
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Theta Dict R is Places th W  k e6421d35ef42 construction uses the P2 M Positivity Theory Siegel Weil Formula Theta Dict R is Places th W  k e6421d35ef42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilThetadictPlaces.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilThetadictPlaces.lean#L16-L33

import Definitions.hex_f6.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_Places
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_c8.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_IsStdCharFOfIsGoodK
import Definitions.hex_83.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilThetadictPlaces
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

theorem P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_isPlaces_thW__k_e6421d35ef42 (B : Base F E) (hB : _root_.UpperTheory.TP.W.GoodK σ B) : Gen.IsPlaces σ B.ψ (thW B) (fun _ => -1) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«ThetaDictR».«isPlaces_thW'_k» := P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_isPlaces_thW__k_e6421d35ef42
