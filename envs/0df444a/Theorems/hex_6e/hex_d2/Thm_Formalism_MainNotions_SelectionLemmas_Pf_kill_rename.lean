-- Prove2me | Theorems.hex_6e.hex_d2.Thm_Formalism_MainNotions_SelectionLemmas_Pf_kill_rename
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.kill_rename
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:44:27.171126+00:00
-- url     : https://prove2.me/theorems/6ed2f782-cb90-5fcc-861c-b12c51088b59
-- title:
--   Pf: kill rename
-- statement:
--   The Pf construction uses the kill rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/KillOfEmpty.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/KillOfEmpty.lean#L11-L22

import Definitions.hex_b0.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CardIcutFilter
import Definitions.hex_5c.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_KillOfEmpty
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.kill_rename {R σ τ : Type} [CommRing R] (f : σ → τ) (S : Set τ) (P : MvPolynomial σ R) :
    kill S (rename f P) = rename f (kill (f ⁻¹' S) P) := by sorry
