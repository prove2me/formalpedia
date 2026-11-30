-- Prove2me | Theorems.hex_81.hex_e3.Thm_Formalism_L2_G_Pend_det_of_colSpan_eq
-- name    : Formalism.L2.G.Pend.det_of_colSpan_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:16:54.698051+00:00
-- url     : https://prove2.me/theorems/81e31b66-1988-596a-8093-1ad0b18f7d46
-- title:
--   Pend: det of col Span eq
-- statement:
--   The Pend construction uses the det of col Span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean#L106-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean#L106-L124

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (W : Type) {Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
variable {W}

theorem Formalism.L2.G.Pend.det_of_colSpan_eq [IsDomain W] [IsFractionRing W Qq] {k : ℕ} (g g' : Matrix (Fin k) (Fin k) Qq)
    (hg : IsUnit g.det) (h : colSpan W g = colSpan W g') : ∃ u : Wˣ, g'.det = g.det * algebraMap W Qq u := by sorry
