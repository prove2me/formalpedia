-- Prove2me | Theorems.hex_6f.hex_f7.Thm_GlobalTheory_SpanGenLocus_exists_local_det
-- name    : GlobalTheory.SpanGenLocus.exists_local_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:51.273977+00:00
-- url     : https://prove2.me/theorems/6ff73dbc-3c62-403a-a979-2ca8291bf1b0
-- title:
--   Span Gen Locus: exists local det
-- statement:
--   The Span Gen Locus construction uses the exists local det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportOfQuotientFlatModule.lean#L118-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportOfQuotientFlatModule.lean#L118-L190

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

theorem GlobalTheory.SpanGenLocus.exists_local_det {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] {r : ℕ}
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r) (s : Fin r → M)
    (p : PrimeSpectrum R) :
    ∃ f g : R, f ∉ p.asIdeal ∧ ∀ q : PrimeSpectrum R, f ∉ q.asIdeal →
      (q ∉ Module.support R (M ⧸ Submodule.span R (Set.range s)) ↔ g ∉ q.asIdeal) := by sorry
