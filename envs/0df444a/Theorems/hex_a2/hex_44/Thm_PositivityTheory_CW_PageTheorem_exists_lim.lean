-- Prove2me | Theorems.hex_a2.hex_44.Thm_PositivityTheory_CW_PageTheorem_exists_lim
-- name    : PositivityTheory.CW.PageTheorem.exists_lim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:00:44.628649+00:00
-- url     : https://prove2.me/theorems/a244fe6f-da24-514e-a7bb-ce73fabe31f3
-- title:
--   Page Theorem: exists lim
-- statement:
--   The Page Theorem construction uses the exists lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/PageTheorem.lean#L75-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/PageTheorem.lean#L75-L132

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_d2.hex_45.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_PageTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined Filter Topology
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.PageTheorem
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [T2Space E] {p : ℕ → Seminorm ℂ E}

theorem PositivityTheory.CW.PageTheorem.exists_lim (hσ : IsURepOn (UJset ε) σ) (hp : WithSeminorms p) (hD : Dens ε σ) (T₀ : H →ₗ[ℂ] E)
    (S : ℕ → List (List (Mx n))) (C : ℕ → ℝ) (hS : ∀ i, Words (lieSet ε) (S i))
    (hC : ∀ i v, IsKFin ε σ v → p i (T₀ v) ≤ C i * sobNorm σ (S i) v) (w : H) (hw : Sm ε σ w) :
    ∃ x : E, ∀ i v, IsKFin ε σ v → p i (x - T₀ v) ≤ |C i| * sobNorm σ (S i) (w - v) := by sorry
