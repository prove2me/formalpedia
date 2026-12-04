-- Prove2me | Theorems.hex_d6.hex_29.Thm_PositivityTheory_SiegelWeilFormula_KSplit_siegel
-- name    : PositivityTheory.SiegelWeilFormula.KSplit.siegel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:54:30.395611+00:00
-- url     : https://prove2.me/theorems/d629489f-f6b2-543f-8feb-5c9346189ae2
-- title:
--   KSplit: siegel
-- statement:
--   The KSplit construction uses the siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaSplitting/SplitCut.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaSplitting/SplitCut.lean#L37-L39

import Definitions.hex_b0.hex_fd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdDecomp
import Definitions.hex_3f.hex_22.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DenseW
import Definitions.hex_c8.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SplitB
import Definitions.hex_8c.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSplitting_SplitW
import Definitions.hex_61.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSplitting_SplitP
import Definitions.hex_3d.hex_16.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSplitting_SplitCut
import Theorems.hex_75.hex_3d.Thm_PositivityTheory_SiegelWeilFormula_KSplitP_siegel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.KSplit.siegel (d : SD σ) {p : d.G} {t : GL (Fin d.n) (AE F E)} (hp : IsPar p t) :
    ∃ C : ℂ, ∀ Φ ∈ d.sch, d.l (d.om p Φ) = C * d.l Φ := by sorry
