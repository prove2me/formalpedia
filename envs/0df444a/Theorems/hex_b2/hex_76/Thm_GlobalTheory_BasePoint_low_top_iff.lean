-- Prove2me | Theorems.hex_b2.hex_76.Thm_GlobalTheory_BasePoint_low_top_iff
-- name    : GlobalTheory.BasePoint.low_top_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:14:06.444084+00:00
-- url     : https://prove2.me/theorems/b2767012-0abf-5485-996e-617110697091
-- title:
--   Base Point: low top iff
-- statement:
--   The Base Point construction uses the low top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeEmbeddingIdealLevel.lean#L60-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeEmbeddingIdealLevel.lean#L60-L71

import Mathlib
import Definitions.hex_4d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPlaceDatumOverNumberField
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.BasePoint
open GlobalTheory.AdjDatumNe Formalism.IndefR.Datum

theorem GlobalTheory.BasePoint.low_top_iff {κ : Type} [Zero κ] [One κ] {n r : ℕ} (hrn : r ≤ n) (y : Matrix (Fin n) (Fin r) κ) :
    (LowZero r y ∧ topL r y = 1) ↔ y = rectOne κ n r := by sorry
