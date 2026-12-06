-- Prove2me | Theorems.hex_75.hex_55.Thm_UpperTheory_V_Cu_TorusWeightSpan_eii
-- name    : UpperTheory.V.Cu.TorusWeightSpan.eii
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:43:17.482432+00:00
-- url     : https://prove2.me/theorems/7555c8be-633f-57d5-be66-661cb643003b
-- title:
--   Torus Weight Span: eii
-- statement:
--   The Torus Weight Span construction uses the eii property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PTorusY.lean#L32-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PTorusY.lean#L32-L69

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_76.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PTorusY
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.TorusWeightSpan

theorem UpperTheory.V.Cu.TorusWeightSpan.eii {Γ K : Type} [Group Γ] [Field K] (r : Γ →* M4 K) (E : Subfield K) (g0 : Γ)
    (hd : (r g0).IsDiag) (hne : ∀ i j, i ≠ j → r g0 i i ≠ r g0 j j) (hE : ∀ i, r g0 i i ∈ E) (i : Fin 4) :
    Matrix.single i i (1 : K) ∈ Submodule.span E (Set.range r) := by sorry
