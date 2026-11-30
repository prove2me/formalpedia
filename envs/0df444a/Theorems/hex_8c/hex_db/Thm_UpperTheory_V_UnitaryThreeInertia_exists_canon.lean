-- Prove2me | Theorems.hex_8c.hex_db.Thm_UpperTheory_V_UnitaryThreeInertia_exists_canon
-- name    : UpperTheory.V.UnitaryThreeInertia.exists_canon
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:29:08.382136+00:00
-- url     : https://prove2.me/theorems/8cdb1488-ad0f-558a-8c0f-9cb6d0a93472
-- title:
--   Unitary Three Inertia: exists canon
-- statement:
--   The Unitary Three Inertia construction uses the exists canon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/CanonEx.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/CanonEx.lean#L10-L12

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_6a.hex_cc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsEigvec
import Definitions.hex_6f.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CanonEx
import Theorems.hex_2c.hex_51.Thm_UpperTheory_Reformulated_B_Qf19_exists_canon

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.exists_canon :
    ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (X : Matrix (Fin 3) (Fin 3) R), (∀ a b, a ≠ b → IsUnit (X a a - X b b)) → (∀ a b, a ≠ b → X a b ∈ maximalIdeal R) → ∃ h, Canon X h := by sorry
