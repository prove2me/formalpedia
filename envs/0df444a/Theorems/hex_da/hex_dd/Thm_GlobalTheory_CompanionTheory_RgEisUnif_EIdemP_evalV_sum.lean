-- Prove2me | Theorems.hex_da.hex_dd.Thm_GlobalTheory_CompanionTheory_RgEisUnif_EIdemP_evalV_sum
-- name    : GlobalTheory.CompanionTheory.RgEisUnif.EIdemP.evalV_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:05:47.070299+00:00
-- url     : https://prove2.me/theorems/dadd9783-60d3-504b-bf26-8a51b17eceac
-- title:
--   EIdem P: eval V sum
-- statement:
--   The EIdem P construction uses the eval V sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalVSum.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalVSum.lean#L20-L36

import Mathlib
import Definitions.hex_9d.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_UniformTransfer_UnitaryIntegralLevel
import Definitions.hex_8a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGlobalDictionary
import Definitions.hex_7b.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanLocalGlobalDictionary
import Definitions.hex_3e.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalVSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisUnif GlobalTheory.CompanionTheory.RgEisUnif.EIdemP
open scoped TensorProduct NNReal Matrix NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Classical

theorem GlobalTheory.CompanionTheory.RgEisUnif.EIdemP.evalV_sum (S : Finset (Pl F)) (u : Pl F) :
    evalV F u (∑ v ∈ S, singleFin v 1) = if u ∈ S then 1 else 0 := by sorry
