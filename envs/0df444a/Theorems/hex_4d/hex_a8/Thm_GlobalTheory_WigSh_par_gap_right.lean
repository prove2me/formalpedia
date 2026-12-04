-- Prove2me | Theorems.hex_4d.hex_a8.Thm_GlobalTheory_WigSh_par_gap_right
-- name    : GlobalTheory.WigSh.par_gap_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:32:08.547383+00:00
-- url     : https://prove2.me/theorems/4da81cd3-7e6d-588d-8b79-be8d966c7f62
-- title:
--   Wig Sh: par gap right
-- statement:
--   The Wig Sh construction uses the par gap right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WignerMapsThreePlacesExists.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WignerMapsThreePlacesExists.lean#L11-L27

import Mathlib
import Definitions.hex_4c.hex_0b.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_AmapsShExists
import Definitions.hex_17.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContractionMapsAtRepresentatives
import Definitions.hex_9d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryMeasureDatumProductMeasureEqOfSameVectors
import Definitions.hex_da.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormAdjointCompIsometryEquiv
import Definitions.hex_82.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerMapsThreePlacesExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutBP2
open GlobalTheory GlobalTheory.WigSh

theorem GlobalTheory.WigSh.par_gap_right (P : M.Par) (hP : P.OK) :
    ∀ i ∈ Finset.Icc 1 (P.k - 1), ∃ N : ℕ, P.u' i - P.u' (i + 1) = (N : ℝ) + 1 := by sorry
