-- Prove2me | Theorems.hex_ba.hex_94.Thm_UpperTheory_V_Alg_M_num_holds
-- name    : UpperTheory.V.Alg.M.num_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:54:15.349537+00:00
-- url     : https://prove2.me/theorems/ba94b52e-dbdc-5309-82a7-39b2bcbc3990
-- title:
--   M: num holds
-- statement:
--   The M construction uses the num holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/FrobeniusInclusionXEqMulQ.lean#L206-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/FrobeniusInclusionXEqMulQ.lean#L206-L283

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_23.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_FrobeniusInclusionXEqMulQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
noncomputable section
open UpperTheory.V.Alg.M.NumericalFunctions

theorem UpperTheory.V.Alg.M.num_holds :
    ∀ (τ : Type) [Fintype τ] (wt : τ → ℤ) (r s r' s' : ℕ), 1 ≤ r → (∀ j, Nat.card {i // wt i = j} = mDims r s r' s' 0 j) →
      ∀ᶠ d in atTop, dif (List.replicate (r - 1) (e 0) ++ (List.replicate s (e 0) ++ List.replicate r' (e 1) ++
          List.replicate s' (e 1) ++ [e 2])) (fun d : Deg 3 => cnt wt (2 * d 0 + 4 * d 2) (2 * d 1 + 2 * d 2)) d = 2 ^ (r - 1 + r') := by sorry
