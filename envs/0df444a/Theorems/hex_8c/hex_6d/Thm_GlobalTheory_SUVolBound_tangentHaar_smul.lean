-- Prove2me | Theorems.hex_8c.hex_6d.Thm_GlobalTheory_SUVolBound_tangentHaar_smul
-- name    : GlobalTheory.SUVolBound.tangentHaar_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:10:29.144939+00:00
-- url     : https://prove2.me/theorems/8c6d66c1-478e-5fd9-ae4e-0f4327bc599d
-- title:
--   SUVol Bound: tangent Haar smul
-- statement:
--   The SUVol Bound construction uses the tangent Haar smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealUnitaryCovolumeSum.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealUnitaryCovolumeSum.lean#L32-L39

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_7e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorProductBoundStatement
import Definitions.hex_58.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianLieVolumeFormulaStatement
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormallyUnramifiedRingOfIntegersIffDifferentIdea
import Definitions.hex_a2.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FinrankEqTwoMulHalfDegree
import Definitions.hex_d3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryLieBasisStatement
import Definitions.hex_02.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLatticeStatement
import Definitions.hex_e9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealUnitaryCovolumeSum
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
noncomputable section
open GlobalTheory GlobalTheory.SUVolBound

theorem GlobalTheory.SUVolBound.tangentHaar_smul {ι : Type} [Fintype ι] {r : ℕ} (H : Subgroup (ι → GL (Fin r) ℂ)) [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (c : ℝ≥0∞) (hc : c ≠ ⊤) (ν : Measure (ι → Fin r → Fin r → ℂ)) :
    tangentHaar H (c • ν) = c • tangentHaar H ν := by sorry
