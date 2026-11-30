-- Prove2me | Theorems.hex_9c.hex_81.Thm_GlobalTheory_Shin_psiG_rootSum_pair_prod_rootSum
-- name    : GlobalTheory.Shin.psiG_rootSum_pair_prod_rootSum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:01:44.734222+00:00
-- url     : https://prove2.me/theorems/9c813ef0-50f4-4635-b62a-61466ec27ea2
-- title:
--   Shin: psi G root Sum pair prod root Sum
-- statement:
--   The Shin construction uses the psi G root Sum pair prod root Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveFunctionCharpolyPairProdRootSum.lean#L11-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveFunctionCharpolyPairProdRootSum.lean#L11-L47

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_a8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusCharacterOrthogonality
import Definitions.hex_7b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenFunctionCharacterSum
import Definitions.hex_8a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSumMinpolyPowEqSumStatement
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyPairProdRootSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin

theorem GlobalTheory.Shin.psiG_rootSum_pair_prod_rootSum : ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ), (∀ x y : AlgebraicClosure F, x ≠ 0 → y ≠ 0 → θ x = θ y → x = y) → ∀ (m k l : ℕ) (e : Fin l → ℕ), 0 < m → ∑ᶠ x, psiG (rootSum θ k) m x * star (chG (fun P => ∏ j, rootSum θ (e j) P) m x) = (Nat.card (GL (Fin m) F) : ℂ) * ((Finset.univ.filter fun a : Fin l → Fin m => k ≡ ∑ j, e j * Nat.card F ^ (a j : ℕ) [MOD Nat.card F ^ m - 1]).card : ℂ) := by sorry
