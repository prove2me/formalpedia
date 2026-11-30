-- Prove2me | Theorems.hex_97.hex_63.Thm_Formalism_MainNotions_StandardLattice_lowB_le_lowS
-- name    : Formalism.MainNotions.StandardLattice.lowB_le_lowS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:02:56.8333+00:00
-- url     : https://prove2.me/theorems/97638ee2-0a54-5428-a002-45ab02398258
-- title:
--   Standard Lattice: low B le low S
-- statement:
--   The Standard Lattice construction uses the low B le low S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeOfExplicitAndCompact.lean#L215-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeOfExplicitAndCompact.lean#L215-L221

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open scoped ENNReal

theorem Formalism.MainNotions.StandardLattice.lowB_le_lowS (D : D7) (sc : Scale) (C : ℝ) (w : ℕ → D.what₂.Tau → ℝ) (hC : 11 ≤ C) :
    lowB D sc C w ≤ lowS D sc w := by sorry
