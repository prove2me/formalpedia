-- Prove2me | Theorems.hex_ab.hex_8e.Thm_PositivityTheory_CW_PageTheorem_sob_add
-- name    : PositivityTheory.CW.PageTheorem.sob_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:26.007854+00:00
-- url     : https://prove2.me/theorems/ab8e7230-755a-5dfc-ad1c-e84ae3283ac3
-- title:
--   Page Theorem: sob add
-- statement:
--   The Page Theorem construction uses the sob add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/PageTheorem.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/PageTheorem.lean#L12-L26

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

theorem PositivityTheory.CW.PageTheorem.sob_add (hσ : IsURepOn (UJset ε) σ) : ∀ S : List (List (Mx n)), Words (lieSet ε) S → ∀ {a b : H},
    Sm ε σ a → Sm ε σ b → sobNorm σ S (a + b) ≤ sobNorm σ S a + sobNorm σ S b := by sorry
