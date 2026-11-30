-- Prove2me | Theorems.hex_c4.hex_b4.Thm_UpperTheory_connectedSpace_spec_local_and_laurent
-- name    : UpperTheory.connectedSpace_spec_local_and_laurent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:20:38.845137+00:00
-- url     : https://prove2.me/theorems/c4b42baa-7126-4fab-89f6-062ca4af6b91
-- title:
--   Upper Theory: connected Space spec local and laurent
-- statement:
--   The Upper Theory construction uses the connected Space spec local and laurent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ConnectedSpaceSpecLocalAndLaurent.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ConnectedSpaceSpecLocalAndLaurent.lean#L88-L91

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_58.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ConnectedSpaceSpecLocalAndLaurent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem UpperTheory.connectedSpace_spec_local_and_laurent :
    ∀ (O : Type) [CommRing O] [IsLocalRing O], ConnectedSpace (Spec (CommRingCat.of O)) ∧ ConnectedSpace (Spec (CommRingCat.of (LaurentPolynomial O))) := by sorry
