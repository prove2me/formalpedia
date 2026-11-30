-- Prove2me | Theorems.hex_b8.hex_4d.Thm_Formalism_MainNotions_flipOneThree_Pf_mem_colSpan_iff
-- name    : Formalism.MainNotions.flipOneThree.Pf.mem_colSpan_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:25:47.313797+00:00
-- url     : https://prove2.me/theorems/b84ded0c-219e-48e7-88e9-67ec5ca60864
-- title:
--   Pf: mem col Span iff
-- statement:
--   The Pf construction uses the mem col Span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/MemColSpanIff.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/MemColSpanIff.lean#L17-L27

import Definitions.hex_4d.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundOfEdgeCount
import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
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
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.mem_colSpan_iff (h : Matrix (Fin k) (Fin k) Qq) (x : Fin k → Qq) :
    x ∈ colSpan W h ↔ ∃ y : Fin k → W, x = fun i => ∑ c, h i c * algebraMap W Qq (y c) := by sorry
