-- Prove2me | Theorems.hex_cb.hex_8b.Thm_P2M_GlobalTheory_BesselDecay_gN_pos__deebd80be9da
-- name    : P2M_GlobalTheory_BesselDecay_gN_pos__deebd80be9da
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:08:35.245289+00:00
-- url     : https://prove2.me/theorems/cb8bcb63-43e5-583d-8e47-b0e96cda5945
-- title:
--   P2 M Global Theory Bessel Decay g N pos  deebd80be9da: P2 M Global Theory Bessel Decay g N pos  deebd80be9da
-- statement:
--   The P2 M Global Theory Bessel Decay g N pos  deebd80be9da construction uses the P2 M Global Theory Bessel Decay g N pos  deebd80be9da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumNonneg.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumNonneg.lean#L15-L16

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_d3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.BesselDecay

theorem P2M_GlobalTheory_BesselDecay_gN_pos__deebd80be9da {k r : ℕ} {a : Mx k r} (ha : a ∈ GG k r) : 0 < B.gN a := by sorry

alias «GlobalTheory».«BesselDecay».«gN_pos'» := P2M_GlobalTheory_BesselDecay_gN_pos__deebd80be9da
