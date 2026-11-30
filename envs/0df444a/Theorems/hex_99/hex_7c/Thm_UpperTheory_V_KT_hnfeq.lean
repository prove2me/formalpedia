-- Prove2me | Theorems.hex_99.hex_7c.Thm_UpperTheory_V_KT_hnfeq
-- name    : UpperTheory.V.KT.hnfeq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:19:49.173952+00:00
-- url     : https://prove2.me/theorems/997c1e0a-54a1-4ba5-a125-ba2eca919a65
-- title:
--   KT: hnfeq
-- statement:
--   The KT construction uses the hnfeq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Hnfeq.lean#L6-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Hnfeq.lean#L6-L41

import Mathlib
import Definitions.hex_a2.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hnfeq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder

theorem UpperTheory.V.KT.hnfeq :
    ∀ (R : Type) [CommRing R] [IsDomain R] (N : ℕ) (r : R), r ≠ 0 → ∀ A A' B B' X : Matrix (Fin N) (Fin N) R,
    A * B = r • (1 : Matrix (Fin N) (Fin N) R) → B * A = r • (1 : Matrix (Fin N) (Fin N) R) →
    A' * B' = r • (1 : Matrix (Fin N) (Fin N) R) → B' * A' = r • (1 : Matrix (Fin N) (Fin N) R) →
    B - B' = r • X → ∃ g : GL (Fin N) R, (g : Matrix (Fin N) (Fin N) R) * A = A' := by sorry
