-- Prove2me | Theorems.hex_8f.hex_56.Thm_GlobalTheory_EisM_tendsto_eulerProduct_LSeries_of_sq
-- name    : GlobalTheory.EisM.tendsto_eulerProduct_LSeries_of_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:32:40.144558+00:00
-- url     : https://prove2.me/theorems/8f56b113-ff38-5530-a246-0c5758b1a422
-- title:
--   Eis M: tendsto euler Product LSeries of sq
-- statement:
--   The Eis M construction uses the tendsto euler Product LSeries of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlobalPositivityIneqMultiplicativeCoeff.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlobalPositivityIneqMultiplicativeCoeff.lean#L13-L35

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_07.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalPositivityEulerFactorPrimeStatement
import Definitions.hex_27.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowInvOneSubOneDivRpowLeStatement
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowZetaTwoAddLeTwoStatement
import Definitions.hex_86.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlobalPositivityIneqMultiplicativeCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.tendsto_eulerProduct_LSeries_of_sq : ∀ (b : ℕ → ℂ) (s : ℝ), 0 < s → b 1 = 1 → (∀ m n : ℕ, m.Coprime n → b (m * n) = b m * b n) → (Summable fun n : ℕ => ‖b n‖ ^ 2 / (n : ℝ) ^ (1 + s)) → Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, ∑' e : ℕ, LSeries.term b ((1 + s : ℝ) : ℂ) (p ^ e)) atTop (𝓝 (LSeries b ((1 + s : ℝ) : ℂ))) := by sorry
