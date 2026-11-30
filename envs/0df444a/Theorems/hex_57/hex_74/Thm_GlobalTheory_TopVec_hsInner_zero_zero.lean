-- Prove2me | Theorems.hex_57.hex_74.Thm_GlobalTheory_TopVec_hsInner_zero_zero
-- name    : GlobalTheory.TopVec.hsInner_zero_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:04:54.252569+00:00
-- url     : https://prove2.me/theorems/5774803b-ec0a-5194-8eb3-4e7abf2da799
-- title:
--   Top Vec: hs Inner zero zero
-- statement:
--   The Top Vec construction uses the hs Inner zero zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HsInnerSelfEqNormSq.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HsInnerSelfEqNormSq.lean#L23-L24

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Jets_ImportsAlt
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_10.hex_47.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HsInnerSelfEqNormSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.TopVec Filter Topology MeasureTheory
open GlobalTheory GlobalTheory.TopVec
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
omit [FiniteDimensional ℂ Wp]

theorem GlobalTheory.TopVec.hsInner_zero_zero : B.hsInner (0 : Wq →L[ℂ] Wp) 0 = 0 := by sorry
