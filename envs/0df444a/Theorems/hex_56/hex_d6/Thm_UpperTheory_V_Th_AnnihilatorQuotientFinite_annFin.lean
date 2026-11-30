-- Prove2me | Theorems.hex_56.hex_d6.Thm_UpperTheory_V_Th_AnnihilatorQuotientFinite_annFin
-- name    : UpperTheory.V.Th.AnnihilatorQuotientFinite.annFin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:32:20.583721+00:00
-- url     : https://prove2.me/theorems/56d625db-76db-4de6-b17c-5bdc8a3677f8
-- title:
--   Annihilator Quotient Finite: ann Fin
-- statement:
--   The Annihilator Quotient Finite construction uses the ann Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/HidaOrdinaryHecke/AnnFin.lean#L5-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/HidaOrdinaryHecke/AnnFin.lean#L5-L112

import Mathlib
import Definitions.hex_cd.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_HidaOrdinaryHecke_AnnFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing

theorem UpperTheory.V.Th.AnnihilatorQuotientFinite.annFin :
    ∀ {O A T M : Type} [CommRing O] [IsNoetherianRing O] [CommRing A] [Algebra O A] [CommRing T] [Algebra O T] [AddCommGroup M] [Module A M] [Module.Finite A M] (x : A →ₐ[O] O) (μ : T →+* Module.End A M), (∀ (o : O) (y : M), μ (algebraMap O T o) y = algebraMap O A o • y) → ∃ I : Ideal T, (∀ t, t ∈ I ↔ ∀ y : M, μ t y ∈ (RingHom.ker x • ⊤ : Submodule A M)) ∧ Module.Finite O (T ⧸ I) := by sorry
