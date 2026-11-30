-- Prove2me | Theorems.hex_d8.hex_47.Thm_GlobalTheory_SWQ_HeisenbergBilinear_Bd_add_right
-- name    : GlobalTheory.SWQ.HeisenbergBilinear.Bd_add_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:45:20.089009+00:00
-- url     : https://prove2.me/theorems/d8471644-600f-512d-9a17-00d5313fcec5
-- title:
--   Heisenberg Bilinear: Bd add right
-- statement:
--   The Heisenberg Bilinear construction uses the Bd add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HalfMulTwoAF.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HalfMulTwoAF.lean#L28-L30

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

theorem GlobalTheory.SWQ.HeisenbergBilinear.Bd_add_right (u x x' : Fin N → R) : Bd R a u (x + x') = Bd R a u x + Bd R a u x' := by sorry
