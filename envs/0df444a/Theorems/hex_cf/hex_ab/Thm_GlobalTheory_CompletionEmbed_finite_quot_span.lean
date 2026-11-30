-- Prove2me | Theorems.hex_cf.hex_ab.Thm_GlobalTheory_CompletionEmbed_finite_quot_span
-- name    : GlobalTheory.CompletionEmbed.finite_quot_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T12:26:19.717812+00:00
-- url     : https://prove2.me/theorems/cfab474c-b37d-4736-b44f-3cc88bb80daf
-- title:
--   Completion Embed: finite quot span
-- statement:
--   The Completion Embed construction uses the finite quot span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinitePadicIntDomainEmbedding.lean#L58-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinitePadicIntDomainEmbedding.lean#L58-L77

import Mathlib
import Definitions.hex_b2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteOfFiniteQuotMapOfIsPrecomplete
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNoetherianRingAdicCompletionOfNoetherian
import Definitions.hex_5b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePadicIntDomainEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompletionEmbed
variable (p : ℕ) [Fact p.Prime] (C : Type) [CommRing C] [IsLocalRing C]

theorem GlobalTheory.CompletionEmbed.finite_quot_span [IsNoetherianRing C] [Finite (ResidueField C)] (hp0 : (p : C) ≠ 0)
    (hprime : ∀ P : Ideal C, P.IsPrime → P ≠ ⊥ → P = maximalIdeal C) :
    Finite (AdicCompletion (maximalIdeal C) C ⧸
      Ideal.span {(p : AdicCompletion (maximalIdeal C) C)}) := by sorry
