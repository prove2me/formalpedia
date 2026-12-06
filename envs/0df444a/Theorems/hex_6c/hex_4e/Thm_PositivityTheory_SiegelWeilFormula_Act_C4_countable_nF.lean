-- Prove2me | Theorems.hex_6c.hex_4e.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_countable_nF
-- name    : PositivityTheory.SiegelWeilFormula.Act.C4.countable_nF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:57:29.251937+00:00
-- url     : https://prove2.me/theorems/6c4e70d7-cacb-5db7-92f6-b1a226c7dee2
-- title:
--   C4: countable n F
-- statement:
--   The C4 construction uses the countable n F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/PadZeroMemNilradical.lean#L88-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/PadZeroMemNilradical.lean#L88-L97

import Definitions.hex_38.hex_66.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_PhzEqFlat
import Definitions.hex_37.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureSplitExactSequenceStatement
import Definitions.hex_84.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicSkewMatricesLocallyCompactGroupStatement
import Definitions.hex_48.hex_e8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_PadZeroMemNilradical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C4
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (L : LD d)

theorem PositivityTheory.SiegelWeilFormula.Act.C4.countable_nF (n : ℕ) (Y : Spc F E n) (b : GL (Fin n ⊕ Fin n) E) : Countable (nF σ Y b) := by sorry
