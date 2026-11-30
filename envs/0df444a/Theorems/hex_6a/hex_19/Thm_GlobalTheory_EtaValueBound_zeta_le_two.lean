-- Prove2me | Theorems.hex_6a.hex_19.Thm_GlobalTheory_EtaValueBound_zeta_le_two
-- name    : GlobalTheory.EtaValueBound.zeta_le_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:04:03.258127+00:00
-- url     : https://prove2.me/theorems/6a19d4f1-b8c2-5495-ad7b-5db3f17aa84b
-- title:
--   Eta Value Bound: zeta le two
-- statement:
--   The Eta Value Bound construction uses the zeta le two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LValEtaBounds.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LValEtaBounds.lean#L18-L30

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_e6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LValEtaBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.EtaValueBound

theorem GlobalTheory.EtaValueBound.zeta_le_two (M : ℕ) (hM : 2 ≤ M) : ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ M ≤ 2 := by sorry
