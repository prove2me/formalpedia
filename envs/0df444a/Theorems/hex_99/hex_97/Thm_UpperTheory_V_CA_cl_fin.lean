-- Prove2me | Theorems.hex_99.hex_97.Thm_UpperTheory_V_CA_cl_fin
-- name    : UpperTheory.V.CA.cl_fin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:17:51.271533+00:00
-- url     : https://prove2.me/theorems/9997332f-2a1b-4860-956d-8796ba000211
-- title:
--   CA: cl fin
-- statement:
--   The CA construction uses the cl fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/ClFin.lean#L57-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/ClFin.lean#L57-L100

import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_25.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ClFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.CA ReciprocityTheory.CA

theorem UpperTheory.V.CA.cl_fin :
    ∀ (O : Type) [CommRing O] (R : Type) [CommRing R] [Algebra O R] [IsLocalRing R] (R' : Type) [CommRing R'] [Algebra O R'] [IsLocalRing R'] [Algebra R R'] [IsScalarTower O R R'] [Module.Finite R R'], IsCL O R → IsCL O R' := by sorry
