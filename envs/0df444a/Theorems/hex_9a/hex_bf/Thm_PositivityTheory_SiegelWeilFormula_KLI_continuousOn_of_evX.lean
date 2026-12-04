-- Prove2me | Theorems.hex_9a.hex_bf.Thm_PositivityTheory_SiegelWeilFormula_KLI_continuousOn_of_evX
-- name    : PositivityTheory.SiegelWeilFormula.KLI.continuousOn_of_evX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:02:25.053595+00:00
-- url     : https://prove2.me/theorems/9abfa458-f47a-522f-9e96-a0b1d97648c4
-- title:
--   KLI: continuous On of ev X
-- statement:
--   The KLI construction uses the continuous On of ev X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/EqZeroOfEvalReal.lean#L164-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/EqZeroOfEvalReal.lean#L164-L181

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d3.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzPolyMulGauss
import Definitions.hex_44.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_EqZeroOfEvalReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.KLI.continuousOn_of_evX {X : Type} [TopologicalSpace X] {S : Set X} (d : ℕ) (φ : X → PX m n)
    (hd : ∀ x ∈ S, (φ x).totalDegree ≤ d) (hc : ∀ u, ContinuousOn (fun x => evX (φ x) u) S) (l : PX m n →ₗ[ℂ] ℂ) :
    ContinuousOn (fun x => l (φ x)) S := by sorry
