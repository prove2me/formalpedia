-- Prove2me | Theorems.hex_d8.hex_9f.Thm_GlobalTheory_CompanionTheory_LocGL_isLSeg_single
-- name    : GlobalTheory.CompanionTheory.LocGL.isLSeg_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:20:15.428585+00:00
-- url     : https://prove2.me/theorems/d89f641c-7858-57c3-8f52-6c96c4903edb
-- title:
--   Loc GL: is LSeg single
-- statement:
--   The Loc GL construction uses the is LSeg single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLSegSingle.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLSegSingle.lean#L7-L26

import Mathlib
import Definitions.hex_6b.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_SatakeSocle_SocleOne
import Definitions.hex_5a.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLSegSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGL

theorem GlobalTheory.CompanionTheory.LocGL.isLSeg_single (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (ρ : IrrGL k) (hρ : ρ.IsCusp) : IsLSeg (Segment.single ρ hρ) ρ.rep := by sorry
