-- Prove2me | Theorems.hex_6e.hex_4e.Thm_Formalism_MainNotions_flipOneThree_Pf_famT
-- name    : Formalism.MainNotions.flipOneThree.Pf.famT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:59:23.877838+00:00
-- url     : https://prove2.me/theorems/6e4e1038-57ad-5ffa-9804-cfa40b31f27b
-- title:
--   Pf: fam T
-- statement:
--   The Pf construction uses the fam T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundSmallDepth.lean#L114-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundSmallDepth.lean#L114-L173

import Definitions.hex_c0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MapMDetUnit
import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} (R : RS p n') {k : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.famT (c : Fin k → R.W ⧸ Ideal.span {(p : R.W)}) (j : Fin k) (a : Fin k → R.W)
    (ha : ∀ i, R.res (a i) * c j = c i) :
    IsEdge p n' 1 (⟨colSpan R.W (mapM (VT R j a) * dj j (p : R.Qq)),
        colSpan R.W (1 : Matrix (Fin k) (Fin k) R.Qq)⟩ : Edge R.W R.Qq k) ∧
      (∀ x ∈ colSpan R.W (mapM (VT R j a) * dj j (p : R.Qq)), ∃ w : Fin k → R.W, x = emb w ∧ phi R c w = 0) ∧
      ∀ i, i ≠ j → (emb (fun l => VT R j a l i) : Fin k → R.Qq) ∈
        colSpan R.W (mapM (VT R j a) * dj j (p : R.Qq)) := by sorry
