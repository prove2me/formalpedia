-- Prove2me | Theorems.hex_68.hex_ce.Thm_P2M_UpperTheory_V_abelian__adicComplete_779552904f11
-- name    : P2M_UpperTheory_V_abelian__adicComplete_779552904f11
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:33:20.340082+00:00
-- url     : https://prove2.me/theorems/68ce1dfe-0dbc-57b7-9270-7601b53ea554
-- title:
--   P2 M Upper Theory V abelian  adic Complete 779552904f11: P2 M Upper Theory V abelian  adic Complete 779552904f11
-- statement:
--   The P2 M Upper Theory V abelian  adic Complete 779552904f11 construction uses the P2 M Upper Theory V abelian  adic Complete 779552904f11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/adicComplete.lean#L8-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/adicComplete.lean#L8-L47

import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
import Definitions.hex_e5.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_MemMaxPow
import Definitions.hex_b3.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_adicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries IsLocalRing UpperTheory.V.abelian₂
open IsDiscreteValuationRing (addVal)
open scoped Pointwise TensorProduct Topology

theorem P2M_UpperTheory_V_abelian__adicComplete_779552904f11 :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O],
      IsAdicComplete (maximalIdeal O⟦X⟧) O⟦X⟧ := by sorry

alias «UpperTheory».«V».«abelian₂».«adicComplete» := P2M_UpperTheory_V_abelian__adicComplete_779552904f11
