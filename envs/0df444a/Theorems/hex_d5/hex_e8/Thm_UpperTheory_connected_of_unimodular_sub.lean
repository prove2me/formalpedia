-- Prove2me | Theorems.hex_d5.hex_e8.Thm_UpperTheory_connected_of_unimodular_sub
-- name    : UpperTheory.connected_of_unimodular_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:34:32.341139+00:00
-- url     : https://prove2.me/theorems/d5e80f3e-c576-53aa-b20c-95aeed917fac
-- title:
--   Upper Theory: connected of unimodular sub
-- statement:
--   The Upper Theory construction uses the connected of unimodular sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ConnectedOfUnimodularSub.lean#L144-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ConnectedOfUnimodularSub.lean#L144-L154

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_3c.hex_39.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ConnectedOfUnimodularSub
import Theorems.hex_00.hex_ef.Thm_P2M_UpperTheory_Aff_RF_sub__rel_f07424e1c9ae
import Theorems.hex_e0.hex_3c.Thm_UpperTheory_Aff_both_to_first_relation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff

theorem UpperTheory.connected_of_unimodular_sub :
    LeafExc → A1 → ∀ (R : Type) [CommRing R] (F : Shv R) (c : ℤ) (d : ℕ) (D : Type) [CommRing D], Conn R F c (CN.map ((Vec D (d + 1)).subι P2 second_property_map) ((Vec D (d + 1)).subι_rel P2 second_property_map)) → Conn R F c (CN.map (bothToFirst D d) (both_to_first_relation D d)) := by sorry
