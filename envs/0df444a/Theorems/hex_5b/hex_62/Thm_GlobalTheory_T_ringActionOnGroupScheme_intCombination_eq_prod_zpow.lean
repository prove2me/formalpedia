-- Prove2me | Theorems.hex_5b.hex_62.Thm_GlobalTheory_T_ringActionOnGroupScheme_intCombination_eq_prod_zpow
-- name    : GlobalTheory.T.ringActionOnGroupScheme_intCombination_eq_prod_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:52:57.272808+00:00
-- url     : https://prove2.me/theorems/5b621412-5a87-533d-a48f-6cd37a59b2e1
-- title:
--   T: ring Action On Group Scheme int Combination eq prod zpow
-- statement:
--   The T construction uses the ring Action On Group Scheme int Combination eq prod zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingActionOnGroupSchemeIntCombinationEqProdZpowStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingActionOnGroupSchemeIntCombinationEqProdZpowStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingActionOnGroupSchemeIntCombinationEqProdZpow
import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_b1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingActionOnGroupSchemeIntCombinationEqProdZpowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ringActionOnGroupScheme_intCombination_eq_prod_zpow : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (O : Type) [Ring O] (act : O → (A ⟶ A)), IsRAct A act → ∀ (r : ℕ) (e : Fin r → O) (c : Fin r → ℤ), act (∑ k, c k • e k) = ∏ k, act (e k) ^ c k := by sorry
