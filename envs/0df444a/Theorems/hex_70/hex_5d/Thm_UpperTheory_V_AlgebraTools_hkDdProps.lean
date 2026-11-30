-- Prove2me | Theorems.hex_70.hex_5d.Thm_UpperTheory_V_AlgebraTools_hkDdProps
-- name    : UpperTheory.V.AlgebraTools.hkDdProps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:28.557869+00:00
-- url     : https://prove2.me/theorems/705d3aaf-eea8-482d-b345-3902760fd60b
-- title:
--   Algebra Tools: hk Dd Props
-- statement:
--   The Algebra Tools construction uses the hk Dd Props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkDdProps.lean#L28-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkDdProps.lean#L28-L53

import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
import Definitions.hex_d9.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDdSpec
import Definitions.hex_0d.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeEqDet
import Definitions.hex_18.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDdProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Equiv UpperTheory.V.AlgebraTools.Hk

theorem UpperTheory.V.AlgebraTools.hkDdProps :
    ∀ (R : Type) [CommRing R] [IsDomain R] (n : ℕ), (∀ x y : MvPolynomial (Fin n) R, dd (x + y) = dd x + dd y) ∧ (∀ z x : MvPolynomial (Fin n) R, z.IsSymmetric → dd (z * x) = z * dd x) ∧
      (∀ x : MvPolynomial (Fin n) R, (dd x).IsSymmetric) ∧
      ∃ D : MvPolynomial (Fin n) R →ₗ[symmetricSubalgebra (Fin n) R] symmetricSubalgebra (Fin n) R, ∀ x, (D x : MvPolynomial (Fin n) R) = dd x := by sorry
