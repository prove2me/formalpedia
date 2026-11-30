-- Prove2me | Theorems.hex_92.hex_2c.Thm_GlobalTheory_SUVol_det_gram_ne_zero
-- name    : GlobalTheory.SUVol.det_gram_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:43:31.451224+00:00
-- url     : https://prove2.me/theorems/922cebc7-4d94-54d7-95d0-763f06d3fa04
-- title:
--   SUVol: det gram ne zero
-- statement:
--   The SUVol construction uses the det gram ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L242-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L242-L258

import Mathlib
import Definitions.hex_da.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompactDualHaar_372789bc53a272b8
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol
open MeasureTheory Filter Topology Matrix Metric Set
open scoped ENNReal NNReal
variable {ι : Type} {r : ℕ} {H : ι → Matrix (Fin r) (Fin r) ℂ}

theorem GlobalTheory.SUVol.det_gram_ne_zero [Fintype ι] (hH : ∀ i, (H i).IsHermitian ∧ (H i).det ≠ 0) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (suLie H)) : (Matrix.of fun k l => trForm (b k).1 (b l).1).det ≠ 0 := by sorry
