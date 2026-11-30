-- Prove2me | Theorems.hex_4a.hex_dc.Thm_UpperTheory_V_Ws_Asm_chain_end
-- name    : UpperTheory.V.Ws.Asm.chain_end
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:39:52.801051+00:00
-- url     : https://prove2.me/theorems/4adc60aa-16f7-54e7-b407-aaa580072613
-- title:
--   Asm: chain end
-- statement:
--   The Asm construction uses the chain end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SomeInOfLocZero.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SomeInOfLocZero.lean#L51-L56

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_1c.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_AlgHomResUnique
import Definitions.hex_b4.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SomeInOfLocZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Asm
variable {O Γ R R' : Type} [CommRing O] [Group Γ] [CommRing R] [CommRing R'] {Φ : Fr O Γ} {a : O →+* R} {P : PD Φ.ι Γ R}

theorem UpperTheory.V.Ws.Asm.chain_end [TopologicalSpace Γ] {P' : PD Φ.ι Γ R} (hP : Φ.IsRes a P) (h : Φ.Chain a P P') :
    Φ.IsRes a P' ∧ Φ.Good a P' := by sorry
