-- Prove2me | Theorems.hex_68.hex_2b.Thm_PositivityTheory_RgUd_TP_Loc_Ptf_eI_sub_one
-- name    : PositivityTheory.RgUd.TP.Loc.Ptf.eI_sub_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T09:03:04.56849+00:00
-- url     : https://prove2.me/theorems/682b62fc-2760-51eb-8f9a-bae3e3f480ec
-- title:
--   Ptf: e I sub one
-- statement:
--   The Ptf construction uses the e I sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/TraceCompSmulRight.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/TraceCompSmulRight.lean#L147-L149

import Mathlib
import Definitions.hex_7a.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_TraceCompSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Ptf
open Classical
attribute [local instance] Ideal.Quotient.field
variable {k R V : Type*} [Field k] [CommRing R] [IsArtinianRing R] [IsReduced R] [Algebra k R]
  [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V] [FiniteDimensional k V]

theorem PositivityTheory.RgUd.TP.Loc.Ptf.eI_sub_one (I : MaximalSpectrum R) : eI I - 1 ∈ I.asIdeal := by sorry
