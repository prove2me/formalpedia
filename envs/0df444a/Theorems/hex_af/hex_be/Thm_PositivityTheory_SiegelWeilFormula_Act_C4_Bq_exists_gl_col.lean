-- Prove2me | Theorems.hex_af.hex_be.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_exists_gl_col
-- name    : PositivityTheory.SiegelWeilFormula.Act.C4.Bq.exists_gl_col
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:56:40.931508+00:00
-- url     : https://prove2.me/theorems/afbe1930-fe7f-5c1b-b5ba-c1b740cd95db
-- title:
--   Bq: exists gl col
-- statement:
--   The Bq construction uses the exists gl col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ParabolicBlockForms/ExistsGlCol.lean#L35-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ParabolicBlockForms/ExistsGlCol.lean#L35-L67

import Definitions.hex_fc.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_QE
import Definitions.hex_0a.hex_5a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_ExistsGlCol
import Theorems.hex_7c.hex_09.Thm_PositivityTheory_SiegelWeilFormula_Afc_exists_gl_col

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

theorem PositivityTheory.SiegelWeilFormula.Act.C4.Bq.exists_gl_col {K : Type} [Field K] {m : ℕ} (i₀ : Fin m) (v : Fin m → K) (hv : v ≠ 0) :
    ∃ a : GL (Fin m) K, ∀ k, a.1 k i₀ = v k := by sorry
