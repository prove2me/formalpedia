-- Prove2me | Theorems.hex_9a.hex_ba.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_gl_col_of_ne
-- name    : PositivityTheory.SiegelWeilFormula.Act.C4.Bq.gl_col_of_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:56:11.18654+00:00
-- url     : https://prove2.me/theorems/9abad2ec-bd69-5d86-a44e-fde6324a96b9
-- title:
--   Bq: gl col of ne
-- statement:
--   The Bq construction uses the gl col of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ParabolicBlockForms/ExistsGlCol.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ParabolicBlockForms/ExistsGlCol.lean#L22-L33

import Definitions.hex_fc.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_QE
import Definitions.hex_0a.hex_5a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_ExistsGlCol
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
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C4
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (L : LD d)
open PositivityTheory.SiegelWeilFormula.Act.C4.Bq
open Matrix

theorem PositivityTheory.SiegelWeilFormula.Act.C4.Bq.gl_col_of_ne {K : Type} [Field K] {m : ℕ} (i₀ : Fin m) (w : Fin m → K) (hw : w i₀ ≠ 0) :
    ∃ a : GL (Fin m) K, ∀ k, a.1 k i₀ = w k := by sorry
