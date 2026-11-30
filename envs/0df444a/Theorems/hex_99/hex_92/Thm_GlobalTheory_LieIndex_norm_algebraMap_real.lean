-- Prove2me | Theorems.hex_99.hex_92.Thm_GlobalTheory_LieIndex_norm_algebraMap_real
-- name    : GlobalTheory.LieIndex.norm_algebraMap_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:40:44.019864+00:00
-- url     : https://prove2.me/theorems/9992e8fb-420e-5da3-92f4-72b40a16488a
-- title:
--   Lie Index: norm algebra Map real
-- statement:
--   The Lie Index construction uses the norm algebra Map real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormTraceFormDetIndex.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormTraceFormDetIndex.lean#L50-L53

import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBasisSpansUnitaryLieStatement
import Definitions.hex_bb.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceProductSkewHermitianRealStatement
import Definitions.hex_d9.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceIntegralOfPreservedLatticeStatement
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceFormSkewHermitianStatement
import Definitions.hex_b5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGramDetEqIndexStatement
import Definitions.hex_38.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormTraceFormDetIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
open GlobalTheory GlobalTheory.LieIndex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LieIndex.norm_algebraMap_real (d : maximalRealSubfield E) :
    Algebra.norm ℚ (algebraMap (maximalRealSubfield E) E d) = (Algebra.norm ℚ d) ^ 2 := by sorry
