-- Prove2me | Theorems.hex_d0.hex_3a.Thm_GlobalTheory_SWQ_HeisenbergBilinear_Bd_smul_left
-- name    : GlobalTheory.SWQ.HeisenbergBilinear.Bd_smul_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:44:59.792954+00:00
-- url     : https://prove2.me/theorems/d03aa4a8-a510-53bc-98a1-08add36b568c
-- title:
--   Heisenberg Bilinear: Bd smul left
-- statement:
--   The Heisenberg Bilinear construction uses the Bd smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HalfMulTwoAF.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HalfMulTwoAF.lean#L32-L34

import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_5f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HalfMulTwoAF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ
variable {F : Type} [Field F] {N : ℕ}
open GlobalTheory.SWQ.HeisenbergBilinear
variable {R : Type} [CommRing R] [Algebra F R] (a : Fin N → F)

theorem GlobalTheory.SWQ.HeisenbergBilinear.Bd_smul_left (t : R) (u x : Fin N → R) : Bd R a (t • u) x = t * Bd R a u x := by sorry
