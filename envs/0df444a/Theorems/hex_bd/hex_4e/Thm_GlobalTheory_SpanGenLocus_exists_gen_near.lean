-- Prove2me | Theorems.hex_bd.hex_4e.Thm_GlobalTheory_SpanGenLocus_exists_gen_near
-- name    : GlobalTheory.SpanGenLocus.exists_gen_near
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:46.599654+00:00
-- url     : https://prove2.me/theorems/bd4e6486-af3d-5871-ab6d-f74a30ef6dbf
-- title:
--   Span Gen Locus: exists gen near
-- statement:
--   The Span Gen Locus construction uses the exists gen near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportOfQuotientFlatModule.lean#L73-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportOfQuotientFlatModule.lean#L73-L116

import Mathlib
import Definitions.hex_ab.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportOfQuotientFlatModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open PrimeSpectrum
open GlobalTheory.SpanGenLocus

theorem GlobalTheory.SpanGenLocus.exists_gen_near {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] (p : PrimeSpectrum R) {r : ℕ}
    (hr : Module.rankAtStalk M p = r) :
    ∃ m : Fin r → M, ∃ f ∉ p.asIdeal, ∀ x : M, f • x ∈ Submodule.span R (Set.range m) := by sorry
