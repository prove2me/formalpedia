-- Prove2me | Theorems.hex_d5.hex_c0.Thm_UpperTheory_Reformulated_B_Ua5_matIrr_conj
-- name    : UpperTheory.Reformulated.B.Ua5.matIrr_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:37:36.26268+00:00
-- url     : https://prove2.me/theorems/d5c0e3fa-d4ff-5fb9-ae6f-af8607a218ef
-- title:
--   Ua5: mat Irr conj
-- statement:
--   The Ua5 construction uses the mat Irr conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MatIrrConj.lean#L9-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MatIrrConj.lean#L9-L45

import Mathlib
import Definitions.hex_4f.hex_e0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatIrrConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Ua5.matIrr_conj :
    ∀ {G R : Type} [inst : Group G] [inst_1 : CommRing R] {m : ℕ} {U : Subgroup G} {a a' : G → Matrix (Fin m) (Fin m) R}
      (h : GL (Fin m) R),
      (∀ g ∈ U, a g = (↑h⁻¹ : Matrix (Fin m) (Fin m) R) * a' g * (↑h : Matrix (Fin m) (Fin m) R)) →
        UpperTheory.Reformulated.B.Ua5.MatIrr U a → UpperTheory.Reformulated.B.Ua5.MatIrr U a' := by sorry
