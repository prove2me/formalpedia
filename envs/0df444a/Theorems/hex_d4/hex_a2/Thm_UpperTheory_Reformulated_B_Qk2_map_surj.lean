-- Prove2me | Theorems.hex_d4.hex_a2.Thm_UpperTheory_Reformulated_B_Qk2_map_surj
-- name    : UpperTheory.Reformulated.B.Qk2.map_surj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:16:44.413466+00:00
-- url     : https://prove2.me/theorems/d4a2d4fe-bda0-4ceb-9b9e-3baec5699e9f
-- title:
--   Qk2: map surj
-- statement:
--   The Qk2 construction uses the map surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MapSurj.lean#L3-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MapSurj.lean#L3-L19

import Mathlib
import Definitions.hex_1e.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk2.map_surj :
    ∀ {A E : Type} [inst : CommRing A] [inst_1 : Ring E]
    [inst_2 : Algebra A E] {E' : Type} [inst_3 : Ring E'] [inst_4 : Algebra A E'] (f : E' →ₐ[A] E),
    Function.Surjective (⇑f : E' → E) →
      ∀ (S : Type) [inst_5 : CommRing S] [inst_6 : Algebra A S],
        Function.Surjective
          (⇑(Algebra.TensorProduct.map (AlgHom.id S S) f) : TensorProduct A S E' → TensorProduct A S E) := by sorry
