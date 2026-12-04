-- Prove2me | Theorems.hex_9c.hex_e2.Thm_GlobalTheory_WachBlock_finrank_sup_span_singleton_of_not_mem
-- name    : GlobalTheory.WachBlock.finrank_sup_span_singleton_of_not_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:07:09.367583+00:00
-- url     : https://prove2.me/theorems/9ce278a1-0f25-5739-993a-f5617dc75716
-- title:
--   Wach Block: finrank sup span singleton of not mem
-- statement:
--   The Wach Block construction uses the finrank sup span singleton of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedBasesBlockTriangularOfReducedEtaleFiltrat.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedBasesBlockTriangularOfReducedEtaleFiltrat.lean#L16-L29

import Mathlib
import Definitions.hex_01.hex_de.Def_Formalism_PieriBlockIdeals_LemmaWFromLattice
import Definitions.hex_c4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBlock
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedIntegralBasisStatement
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentSeriesAdaptedBasisCoordsVanishBeyondFinraStatement
import Definitions.hex_69.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalEntryOfSemilinearModSubspaceStatement
import Definitions.hex_f0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasesBlockTriangularOfReducedEtaleFiltrat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.ExpFrame PowerSeries Formalism.CohomologicalDescent.FrobeniusPeriodChange
open GlobalTheory GlobalTheory.WachBlock

theorem GlobalTheory.WachBlock.finrank_sup_span_singleton_of_not_mem : ∀ (K : Type) [Field K] (n : ℕ) (W : Submodule K (Fin n → K)) (x : Fin n → K), x ∉ W → Module.finrank K ↥(W ⊔ Submodule.span K {x}) = Module.finrank K W + 1 := by sorry
