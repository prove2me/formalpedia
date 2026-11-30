-- Prove2me | Theorems.hex_cf.hex_c3.Thm_PositivityTheory_RgUd_TP_Loc_Psplit_exists_clopen_in
-- name    : PositivityTheory.RgUd.TP.Loc.Psplit.exists_clopen_in
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:51:04.051158+00:00
-- url     : https://prove2.me/theorems/cfc38f65-3ca3-57e9-8de1-0153141cc132
-- title:
--   Psplit: exists clopen in
-- statement:
--   The Psplit construction uses the exists clopen in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/ExistsClopenSep.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/ExistsClopenSep.lean#L17-L32

import Definitions.hex_29.hex_e2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_LocChi
import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_a6.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ExistsClopenSep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Psplit
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

theorem PositivityTheory.RgUd.TP.Loc.Psplit.exists_clopen_in {S A B : Set X} (hSc : IsCompact S) (hSo : IsOpen S) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) : ∃ W : Set X, IsClopen W ∧ W ⊆ S ∧ A ∩ S ⊆ W ∧ Disjoint W B := by sorry
