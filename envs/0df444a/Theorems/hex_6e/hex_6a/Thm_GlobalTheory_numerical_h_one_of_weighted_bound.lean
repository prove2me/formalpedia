-- Prove2me | Theorems.hex_6e.hex_6a.Thm_GlobalTheory_numerical_h_one_of_weighted_bound
-- name    : GlobalTheory.numerical_h_one_of_weighted_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:26:41.312746+00:00
-- url     : https://prove2.me/theorems/6e6a878d-b0bc-5993-ac05-b10a2befed95
-- title:
--   Global Theory: numerical h one of weighted bound
-- statement:
--   The Global Theory construction uses the numerical h one of weighted bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RamOverZRealPos.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RamOverZRealPos.lean#L13-L30

import Mathlib
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_6d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RamOverZRealPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory

theorem GlobalTheory.numerical_h_one_of_weighted_bound : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j), ∀ (large₂ : SizeData₂ D) (wL : WeightFamilies.Wt D j) (nus : HeightOneSpectrum (𝓞 T.Q.c.F) → ℝ), Formalism.MainNotions.Gaps.EtaleWeightGaps.WeightedPrimeSumBoundAlt large₂ (recPJ h j hj) wL nus → NumericalH1Condition T.Q.c (fun la => nus la / (ramOverZ la : ℝ)) (WeightAlgebra.PN D large₂) wL.size ∧ nuOf T.Q.c (fun la => nus la / (ramOverZ la : ℝ)) = nus := by sorry
