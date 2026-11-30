-- Prove2me | Theorems.hex_8c.hex_f1.Thm_GlobalTheory_SectionGaugeCompare_gauge_section_mul_block
-- name    : GlobalTheory.SectionGaugeCompare.gauge_section_mul_block
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:01:38.568042+00:00
-- url     : https://prove2.me/theorems/8cf1a504-edf7-467f-b07d-5fd42f3c9a54
-- title:
--   Section Gauge Compare: gauge section mul block
-- statement:
--   The Section Gauge Compare construction uses the gauge section mul block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/QuadricPointGaugeSectionMulBlockCompare.lean#L41-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/QuadricPointGaugeSectionMulBlockCompare.lean#L41-L201

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_67.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugeSectionMulBlockCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.SectionGaugeCompare
variable {P Q P' Q' : ℕ}
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
variable {P Q P' Q' : ℕ}

theorem GlobalTheory.SectionGaugeCompare.gauge_section_mul_block : ∀ (P Q P' Q' : ℕ)
    (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)) (j : _root_.Formalism.BasicNotions.UpqT P' Q' → _root_.Formalism.BasicNotions.UpqT P Q),
    _root_.GlobalTheory.CompactDualQuot.IsBlockEmb e j → ∀ t : ℝ, 1 < t → ∃ δ : ℝ, 0 < δ ∧
      ∀ (y : _root_.GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding.Sp P Q) (a : _root_.Formalism.BasicNotions.UpqT P Q), _root_.GlobalTheory.CompactDualQuot.ptGauge e y < δ →
        _root_.GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding.act a (_root_.GlobalTheory.CompactDualQuot.baseVec e) = y →
        (∀ b, ‖_root_.Formalism.BasicNotions.UpqT.mat a (e none) (e (some b))‖ = ‖y (e (some b))‖) →
        (∀ i b, ‖(_root_.Formalism.BasicNotions.UpqT.mat a - 1) (e (some i)) (e (some b))‖ =
          ‖y (e (some i))‖ * ‖y (e (some b))‖ / ‖1 + y (e none)‖) →
        ∀ g : _root_.Formalism.BasicNotions.UpqT P' Q', _root_.GlobalTheory.CompactDualQuot.ptGauge e y + _root_.GlobalTheory.CompactDualQuot.gauge g ≤
            t * _root_.GlobalTheory.CompactDualQuot.gauge (a * j g) ∧
          _root_.GlobalTheory.CompactDualQuot.gauge (a * j g) ≤
            t * (_root_.GlobalTheory.CompactDualQuot.ptGauge e y + _root_.GlobalTheory.CompactDualQuot.gauge g) := by sorry
