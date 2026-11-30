-- Prove2me | Theorems.hex_88.hex_0b.Thm_PositivityTheory_RgUd_TP_Loc_Ptf_xq_pow
-- name    : PositivityTheory.RgUd.TP.Loc.Ptf.xq_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T09:03:28.411934+00:00
-- url     : https://prove2.me/theorems/880b64d8-6f2a-5b35-936c-595b149ef419
-- title:
--   Ptf: xq pow
-- statement:
--   The Ptf construction uses the xq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/TraceCompSmulRight.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/TraceCompSmulRight.lean#L51-L54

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
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem PositivityTheory.RgUd.TP.Loc.Ptf.xq_pow (I : Ideal R) (x : V →ₗ[R] V) (m : ℕ) : xq I (x ^ m) = xq I x ^ m := by sorry
