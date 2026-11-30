-- Prove2me | Theorems.hex_7a.hex_01.Thm_GlobalTheory_Dec_IwKC_continuous_of_closed_graph
-- name    : GlobalTheory.Dec.IwKC.continuous_of_closed_graph
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:43:33.690871+00:00
-- url     : https://prove2.me/theorems/7a01990b-0b48-5965-a20a-3f570d4e4f69
-- title:
--   Iw KC: continuous of closed graph
-- statement:
--   The Iw KC construction uses the continuous of closed graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L230-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompComplexifiedMaxCompact.lean#L230-L243

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.IwKC
variable {n : ℕ}

theorem GlobalTheory.Dec.IwKC.continuous_of_closed_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {f : X → Y} (h : IsClosed {p : X × Y | p.2 = f p.1}) : Continuous f := by sorry
