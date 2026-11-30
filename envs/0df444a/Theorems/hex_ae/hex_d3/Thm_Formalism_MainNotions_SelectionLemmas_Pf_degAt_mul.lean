-- Prove2me | Theorems.hex_ae.hex_d3.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_mul
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.degAt_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:28:43.740767+00:00
-- url     : https://prove2.me/theorems/aed32473-db0e-51d4-8aad-448196680ceb
-- title:
--   Pf: deg At mul
-- statement:
--   The Pf construction uses the deg At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/AllowedLettersOfLateRows.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/AllowedLettersOfLateRows.lean#L85-L91

import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
import Definitions.hex_25.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AllowedLettersOfLateRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ} {x : ι}

theorem Formalism.MainNotions.SelectionLemmas.Pf.degAt_mul {d d' : ℕ} {P Q : MvPolynomial (ι × Fin n) R} (hP : DegAt x d P) (hQ : DegAt x d' Q) :
    DegAt x (d + d') (P * Q) := by sorry
