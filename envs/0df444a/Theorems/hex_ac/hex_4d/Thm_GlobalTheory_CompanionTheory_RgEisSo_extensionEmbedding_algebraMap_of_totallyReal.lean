-- Prove2me | Theorems.hex_ac.hex_4d.Thm_GlobalTheory_CompanionTheory_RgEisSo_extensionEmbedding_algebraMap_of_totallyReal
-- name    : GlobalTheory.CompanionTheory.RgEisSo.extensionEmbedding_algebraMap_of_totallyReal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:53:37.759768+00:00
-- url     : https://prove2.me/theorems/ac4d4570-6bf0-5fd2-b380-f89ad2b3b849
-- title:
--   Rg Eis So: extension Embedding algebra Map of totally Real
-- statement:
--   The Rg Eis So construction uses the extension Embedding algebra Map of totally Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExtensionEmbeddingAlgebraMapOfTotallyReal.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExtensionEmbeddingAlgebraMapOfTotallyReal.lean#L31-L45

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_41.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtensionEmbeddingAlgebraMapOfTotallyReal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped NumberField.AdeleRing NumberField.LiesOver TensorProduct
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.RgEisSo.extensionEmbedding_algebraMap_of_totallyReal (hF : IsTotallyReal F) (w : InfinitePlace E)
    (z : (w.comap (algebraMap F E)).Completion) :
    extensionEmbedding w (algebraMap (w.comap (algebraMap F E)).Completion w.Completion z) =
      extensionEmbedding (w.comap (algebraMap F E)) z := by sorry
