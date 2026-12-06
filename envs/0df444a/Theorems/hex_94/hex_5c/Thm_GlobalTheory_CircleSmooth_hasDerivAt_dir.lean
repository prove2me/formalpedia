-- Prove2me | Theorems.hex_94.hex_5c.Thm_GlobalTheory_CircleSmooth_hasDerivAt_dir
-- name    : GlobalTheory.CircleSmooth.hasDerivAt_dir
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:50:06.703043+00:00
-- url     : https://prove2.me/theorems/945cfc82-d6fa-54e5-90e7-743c9145a9de
-- title:
--   Circle Smooth: has Deriv At dir
-- statement:
--   The Circle Smooth construction uses the has Deriv At dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModerateEisensteinHolomorphicBall.lean#L144-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModerateEisensteinHolomorphicBall.lean#L144-L149

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModerateEisensteinHolomorphicDerivative
import Definitions.hex_39.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsSecondKindFormPreservingGroup
import Definitions.hex_2a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixOneParameterGroupEqExpOfContinuous
import Definitions.hex_b4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdOfFnEqSingle
import Definitions.hex_b2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModerateEisensteinHolomorphicBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.CircleSmooth

theorem GlobalTheory.CircleSmooth.hasDerivAt_dir {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : X → Y} {L : X →L[ℝ] Y} {t : X} (h : HasFDerivAt Φ L t) (v : X) :
    HasDerivAt (fun u : ℝ => Φ (t + u • v)) (L v) 0 := by sorry
