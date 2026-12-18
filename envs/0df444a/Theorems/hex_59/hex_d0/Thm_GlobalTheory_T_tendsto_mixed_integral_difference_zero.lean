-- Prove2me | Theorems.hex_59.hex_d0.Thm_GlobalTheory_T_tendsto_mixed_integral_difference_zero
-- name    : GlobalTheory.T.tendsto_mixed_integral_difference_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:30:52.031755+00:00
-- url     : https://prove2.me/theorems/59d0c487-d196-55d0-abee-78d53edbfa7a
-- title:
--   T: tendsto mixed integral difference zero
-- statement:
--   The T construction uses the tendsto mixed integral difference zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoMixedIntegralDifferenceZeroStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoMixedIntegralDifferenceZeroStatement.lean#L12-L13

import Mathlib
import Definitions.hex_80.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralDifferenceZero
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralDifferenceZeroStatement
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open GlobalTheory.ArDegIndep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tendsto_mixed_integral_difference_zero : Hypotheses2 → HypothesesH → OnObj fun D O A T H h => ∀ x' : GlobalTheory.ShFam.ToroidalCompactificationData O.s, ∀ B : ℝ, 2 ≤ B → ∀ u : Wt O.Y, (∀ τ, StrictAnti (u τ)) → ∀ (c : O.Y.Comp) (i : ℕ), i ≤ dimY O.Y → Tendsto (fun R : ℝ => (T.M c).int (fun k : Fin (dimY O.Y) => (T.K B c).c1 (if (k : ℕ) < i then T.L B c u + (T.K B c).ar ((T.F c).phR R u) else T.L B c u + (T.K B c).ar (psiOf h x' R u c))) ((T.F c).phR R u - psiOf h x' R u c)) atTop (𝓝 0) := by sorry
