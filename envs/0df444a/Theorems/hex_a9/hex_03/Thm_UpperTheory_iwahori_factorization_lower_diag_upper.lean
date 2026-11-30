-- Prove2me | Theorems.hex_a9.hex_03.Thm_UpperTheory_iwahori_factorization_lower_diag_upper
-- name    : UpperTheory.iwahori_factorization_lower_diag_upper
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:19:27.510504+00:00
-- url     : https://prove2.me/theorems/a90382c8-aebc-5d5f-bae0-2739ecffa5b6
-- title:
--   Upper Theory: iwahori factorization lower diag upper
-- statement:
--   The Upper Theory construction uses the iwahori factorization lower diag upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/IwahoriFactorizationLowerDiagUpper.lean#L6-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/IwahoriFactorizationLowerDiagUpper.lean#L6-L42

import Definitions.hex_7e.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrSMul
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_d2.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_IwahoriFactorizationLowerDiagUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.iwahori_factorization_lower_diag_upper :
    ∀ {H Q : Type} [CommRing Q] (r : H → Matrix (Fin 3) (Fin 3) Q) (ψ : Fin 3 → H → Q) (s₀ : H), (∀ i j, i ≠ j → IsUnit (ψ i s₀ - ψ j s₀)) → (∀ s i j, i < j → r s i j = 0) → (∀ s i, r s i i = ψ i s) → (∀ g, ordProd r ψ g = 0) → ∃ α β γ : Q, ∀ s, r s 1 0 = (ψ 0 s - ψ 1 s) * α ∧ r s 2 1 = (ψ 1 s - ψ 2 s) * β ∧ r s 2 0 = (ψ 0 s - ψ 2 s) * γ - (ψ 1 s - ψ 2 s) * (α * β) := by sorry
