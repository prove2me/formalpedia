-- Prove2me | Theorems.hex_4c.hex_32.Thm_P2M_GlobalTheory_PackLoc_UH_mul__87fad859641b
-- name    : P2M_GlobalTheory_PackLoc_UH_mul__87fad859641b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:10:10.730485+00:00
-- url     : https://prove2.me/theorems/4c32dd23-092c-5a2f-afba-3e0558a011ec
-- title:
--   P2 M Global Theory Pack Loc UH mul  87fad859641b: P2 M Global Theory Pack Loc UH mul  87fad859641b
-- statement:
--   The P2 M Global Theory Pack Loc UH mul  87fad859641b construction uses the P2 M Global Theory Pack Loc UH mul  87fad859641b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsArchimedeanSignatureFrames.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsArchimedeanSignatureFrames.lean#L34-L41

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Adapted
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_1f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BranchingHypothesesGridParametersLargeScaleStatement
import Definitions.hex_c2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbLEqEmbOptL
import Definitions.hex_e0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsKStableOfMemLowKSub
import Definitions.hex_e7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSignatureMatrixExtensionStatement
import Definitions.hex_56.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryHaarCoordinateReversalPositiveMultipleStatement
import Definitions.hex_74.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVectorMatrixCoeffIntegrableStatement
import Definitions.hex_fe.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixCoefficientDecayInFrameOfTranslateDecayStatement
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjSmoothVectorConjugateModelMemSmoothStatement
import Definitions.hex_4f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslatedMatrixCoefficientInAdaptedFrameStatement
import Definitions.hex_16.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateModelFrameMatrixFactsAtPlaceStatement
import Definitions.hex_5a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransversalCoefficientDecayAtRealPlaceStatement
import Definitions.hex_dc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixCoefficientLipschitzAtRealPlaceStatement
import Definitions.hex_1a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanSignatureFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PackLoc

theorem P2M_GlobalTheory_PackLoc_UH_mul__87fad859641b {n : ℕ} {H a b : Matrix (Fin n) (Fin n) ℂ} (ha : a ∈ Formalism.QuantumDeterminants.UH H) (hb : b ∈ Formalism.QuantumDeterminants.UH H) :
    a * b ∈ Formalism.QuantumDeterminants.UH H := by sorry

alias «GlobalTheory».«PackLoc».«UH_mul'» := P2M_GlobalTheory_PackLoc_UH_mul__87fad859641b
