-- Prove2me | Theorems.hex_95.hex_41.Thm_UpperTheory_GalS_Dbl_span_pair
-- name    : UpperTheory.GalS.Dbl.span_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:07:34.81974+00:00
-- url     : https://prove2.me/theorems/954104d0-8518-4f88-bde7-4207d7401346
-- title:
--   Dbl: span pair
-- statement:
--   The Dbl construction uses the span pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SpanMulMem.lean#L18-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SpanMulMem.lean#L18-L58

import Mathlib
import Definitions.hex_2f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SpanMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Dbl
open Polynomial Matrix

theorem UpperTheory.GalS.Dbl.span_pair {k Γ : Type} [Field k] [Monoid Γ] {a t : ℕ} (ha : 2 ≤ a) (ρ : Γ →* Matrix (Fin a) (Fin a) k)
    (χ : Fin t → Γ →* k) (hχ : Function.Injective χ) (hρ : Submodule.span k (Set.range ρ) = ⊤)
    (M : Matrix (Fin a) (Fin a) k) (v : Fin t → k) :
    (M, v) ∈ Submodule.span k (Set.range (ρ.prod (Pi.monoidHom χ))) := by sorry
