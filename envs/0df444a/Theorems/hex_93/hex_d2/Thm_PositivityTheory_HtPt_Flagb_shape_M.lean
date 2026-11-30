-- Prove2me | Theorems.hex_93.hex_d2.Thm_PositivityTheory_HtPt_Flagb_shape_M
-- name    : PositivityTheory.HtPt.Flagb.shape_M
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:31.995073+00:00
-- url     : https://prove2.me/theorems/93d25deb-944c-5682-a726-40289213e2d2
-- title:
--   Flagb: shape M
-- statement:
--   The Flagb construction uses the shape M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L215-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L215-L252

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
variable {o Ω L : Type} [CommRing o] [Field Ω] [Algebra o Ω] {A : Subalgebra o Ω} [AddCommGroup L] [Module Ω L]

theorem PositivityTheory.HtPt.Flagb.shape_M (P : L →ₗ[Ω] L) {r : ℕ} (b₀ : Fin r → L) (hb₀ : LinearIndependent Ω b₀)
    (hP : ∀ e, P e ∈ Submodule.span Ω (Set.range b₀))
    (e : Fin r → Ω) (he : ∀ a, e a ≠ 0) :
    ∃ wM : Fin r → Module.Dual Ω L, ∀ (A : Subalgebra o Ω) (N : Submodule A (Module.Dual Ω L)), (∀ w ∈ N, w ∘ₗ P = w) →
      ∀ (c : Fin r → Ω) (n : Module.Basis (Fin r) A N),
        (∀ i, (∀ j < i, (n i).1 (b₀ j) = 0) ∧ (n i).1 (b₀ i) = c i.rev * e i.rev) →
        ∃ bM : Module.Basis (Fin r) A N, ∀ a, ∃ cf : Fin r → Ω, (∀ a', a < a' → cf a' = 0) ∧ cf a = c a ∧
          (bM a).1 = ∑ a', cf a' • wM a' := by sorry
