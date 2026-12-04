-- Prove2me | Theorems.hex_d5.hex_68.Thm_PositivityTheory_SiegelWeilFormula_wM_sq
-- name    : PositivityTheory.SiegelWeilFormula.wM_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:04:52.61853+00:00
-- url     : https://prove2.me/theorems/d5682461-1b10-52bb-814d-db0b71c721f1
-- title:
--   Siegel Weil Formula: w M sq
-- statement:
--   The Siegel Weil Formula construction uses the w M sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/WeylCubeConjUnipotent.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/WeylCubeConjUnipotent.lean#L21-L23

import Definitions.hex_b2.hex_7d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_MatrixRepMul
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_ce.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_WeylCubeConjUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.wM_sq {R : Type} [CommRing R] (e : R) : wM n e * wM n e = e • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) := by sorry
