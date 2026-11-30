-- Prove2me | Theorems.hex_b2.hex_cb.Thm_GlobalTheory_SecondComponentSum_snd_eq_sum
-- name    : GlobalTheory.SecondComponentSum.snd_eq_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:08:46.951906+00:00
-- url     : https://prove2.me/theorems/b2cbfa3e-8d07-4c76-8c9c-0a9be2f461d8
-- title:
--   Second Component Sum: snd eq sum
-- statement:
--   The Second Component Sum construction uses the snd eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SndEqSum.lean#L5-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SndEqSum.lean#L5-L46

import Mathlib
import Definitions.hex_a9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SndEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SecondComponentSum

theorem GlobalTheory.SecondComponentSum.snd_eq_sum {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {D : ℕ}
    (f : Fin D → A) (B : Module.Basis (Fin D) A Ω[A⁄k])
    (hB : ∀ i : Fin D, B i = KaehlerDifferential.D k A (f i))
    {K : Type} [Field K] (θ : A →+* DualNumber K)
    (hθ : ∀ a : k, TrivSqZeroExt.snd (θ (algebraMap k A a)) = (0 : K)) (s : A) :
    TrivSqZeroExt.snd (θ s) = ∑ b : Fin D, TrivSqZeroExt.snd (θ (f b)) *
      TrivSqZeroExt.fst (θ ((LinearMap.compDer (Module.Basis.coord B b)
        (KaehlerDifferential.D k A)) s)) := by sorry
