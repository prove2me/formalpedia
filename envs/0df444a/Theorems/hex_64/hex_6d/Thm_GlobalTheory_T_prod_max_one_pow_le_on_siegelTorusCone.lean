-- Prove2me | Theorems.hex_64.hex_6d.Thm_GlobalTheory_T_prod_max_one_pow_le_on_siegelTorusCone
-- name    : GlobalTheory.T.prod_max_one_pow_le_on_siegelTorusCone
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:26:45.981554+00:00
-- url     : https://prove2.me/theorems/646d22a3-3219-5e6b-ae11-1f6280e38336
-- title:
--   T: prod max one pow le on siegel Torus Cone
-- statement:
--   The T construction uses the prod max one pow le on siegel Torus Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdMaxOnePowLeOnSiegelTorusConeStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdMaxOnePowLeOnSiegelTorusConeStatement.lean#L12-L13

import Mathlib
import Definitions.hex_a9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMaxOnePowLeOnSiegelTorusCone
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_b0.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMaxOnePowLeOnSiegelTorusConeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prod_max_one_pow_le_on_siegelTorusCone : ∀ (r m e : ℕ) (c : ℝ), 0 < c → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ GlobalTheory.SiegelSet.cone r c, ∏ k : Fin r ⊕ Fin r ⊕ Fin m, max 1 (Sum.elim t (Sum.elim (fun i => (t i)⁻¹) (fun _ => (1 : ℝ))) k) ^ e ≤ C * ∏ i, t i ^ e := by sorry
