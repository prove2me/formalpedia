-- Prove2me | Theorems.hex_b8.hex_6b.Thm_Formalism_MainNotions_flipOneThree_Pf_famS
-- name    : Formalism.MainNotions.flipOneThree.Pf.famS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:59:25.141478+00:00
-- url     : https://prove2.me/theorems/b86b25dc-5c42-50f8-b832-759e7743e659
-- title:
--   Pf: fam S
-- statement:
--   The Pf construction uses the fam S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundSmallDepth.lean#L50-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundSmallDepth.lean#L50-L98

import Definitions.hex_c0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MapMDetUnit
import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.flipOneThree.Pf.famS (v : Fin k → R.W ⧸ Ideal.span {(p : R.W)}) (hv : v ≠ 0) :
    ∃ e : Edge R.W R.Qq k, IsEdge p n' 1 e ∧ e.src = colSpan R.W (1 : Matrix (Fin k) (Fin k) R.Qq) ∧
      ∃ vt : Fin k → R.W, (∀ i, R.res (vt i) = v i) ∧
        ((fun i => (p : R.Qq)⁻¹ * algebraMap R.W R.Qq (vt i)) ∈ e.tgt) ∧
        ∀ x ∈ e.tgt, ∃ (y : R.W) (s : Fin k → R.W),
          x = fun i => algebraMap R.W R.Qq (vt i) * (p : R.Qq)⁻¹ * algebraMap R.W R.Qq y +
            algebraMap R.W R.Qq (s i) := by sorry
