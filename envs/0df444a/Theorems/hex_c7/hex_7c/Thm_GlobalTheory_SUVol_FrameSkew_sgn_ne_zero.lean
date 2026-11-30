-- Prove2me | Theorems.hex_c7.hex_7c.Thm_GlobalTheory_SUVol_FrameSkew_sgn_ne_zero
-- name    : GlobalTheory.SUVol.FrameSkew.sgn_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:43:24.731254+00:00
-- url     : https://prove2.me/theorems/c77c56bd-f898-5649-8fe2-aa2521e28ea4
-- title:
--   Frame Skew: sgn ne zero
-- statement:
--   The Frame Skew construction uses the sgn ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryLieAlgebraEntriesOrthonormalFrame.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryLieAlgebraEntriesOrthonormalFrame.lean#L21-L22

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_96.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLieAlgebraEntriesOrthonormalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.FrameSkew

theorem GlobalTheory.SUVol.FrameSkew.sgn_ne_zero (p0 a : ℕ) : sgn p0 a ≠ 0 := by sorry
