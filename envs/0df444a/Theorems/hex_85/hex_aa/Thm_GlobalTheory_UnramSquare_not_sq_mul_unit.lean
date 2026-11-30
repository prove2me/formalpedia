-- Prove2me | Theorems.hex_85.hex_aa.Thm_GlobalTheory_UnramSquare_not_sq_mul_unit
-- name    : GlobalTheory.UnramSquare.not_sq_mul_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:11:21.505087+00:00
-- url     : https://prove2.me/theorems/85aa01e6-8176-4bb5-bb75-d752cbe790bc
-- title:
--   Unram Square: not sq mul unit
-- statement:
--   The Unram Square construction uses the not sq mul unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NotSqMulUnit.lean#L7-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NotSqMulUnit.lean#L7-L44

import Mathlib
import Definitions.hex_91.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotSqMulUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.UnramSquare

theorem GlobalTheory.UnramSquare.not_sq_mul_unit (K : Type) [Field K] [NumberField K] (Q : Ideal (𝓞 K)) [Q.IsMaximal] :
    Algebra.IsUnramifiedAt ℤ Q → ∀ p : ℕ, p.Prime → (p : 𝓞 K) ∈ Q → ∀ y u : 𝓞 K, u ∉ Q →
      y ^ 2 = (p : 𝓞 K) * u → False := by sorry
