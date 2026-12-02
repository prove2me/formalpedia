-- Prove2me | Theorems.hex_73.hex_0b.Thm_UpperTheory_Reformulated_B_FreeAtCompGaloisEmbedding_freeRes
-- name    : UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.freeRes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:40.181163+00:00
-- url     : https://prove2.me/theorems/730b0c82-b681-5d3b-aaaa-0bdffc56d516
-- title:
--   Free At Comp Galois Embedding: free Res
-- statement:
--   The Free At Comp Galois Embedding construction uses the free Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FreeRatios.lean#L131-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FreeRatios.lean#L131-L154

import Mathlib
import Definitions.hex_d6.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FreeRatios
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.freeRes :
    ∀ {Ω : Type} [inst : Field Ω] [inst_1 : CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [inst_3 : Fact (Nat.Prime l)] (L : Type)
      [inst_4 : Field L] [inst_5 : NumberField L] [inst_6 : Algebra L Ω] [IsAlgClosure L Ω]
      (W : UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.G ℚ Ω →* GL (Fin (2 : ℕ)) (UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.Qbar l)),
      UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.FreeAt l W → UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.FreeAt l (W.comp (UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.galEmb ℚ L Ω)) := by sorry
