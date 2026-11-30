-- Prove2me | Theorems.hex_ce.hex_87.Thm_GlobalTheory_T_unitaryExpLieBall_comparable_entryGauge
-- name    : GlobalTheory.T.unitaryExpLieBall_comparable_entryGauge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:52:26.382529+00:00
-- url     : https://prove2.me/theorems/ce873018-de84-5cff-81d5-46b3a264dbd9
-- title:
--   T: unitary Exp Lie Ball comparable entry Gauge
-- statement:
--   The T construction uses the unitary Exp Lie Ball comparable entry Gauge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryExpLieBallComparableEntryGaugeStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryExpLieBallComparableEntryGaugeStatement.lean#L11-L12

import Mathlib
import Definitions.hex_76.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryExpLieBallComparableEntryGauge
import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_95.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryExpLieBallComparableEntryGaugeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryExpLieBall_comparable_entryGauge : ∀ (P Q : ℕ) (t : ℝ), 1 < t → ∀ᶠ r in 𝓝[>] (0 : ℝ), expBall P Q (t⁻¹ * r) ⊆ {g : UpqT P Q | gauge g < r} ∧ {g : UpqT P Q | gauge g < r} ⊆ expBall P Q (t * r) := by sorry
