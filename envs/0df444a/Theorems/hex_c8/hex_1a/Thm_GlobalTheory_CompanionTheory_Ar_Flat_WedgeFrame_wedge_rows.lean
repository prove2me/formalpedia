-- Prove2me | Theorems.hex_c8.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_wedge_rows
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame.wedge_rows
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:46:18.453913+00:00
-- url     : https://prove2.me/theorems/c81aa445-0421-496b-8e98-b9985d2781ef
-- title:
--   Wedge Frame: wedge rows
-- statement:
--   The Wedge Frame construction uses the wedge rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitWedge.lean#L5-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitWedge.lean#L5-L25

import Mathlib
import Definitions.hex_25.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitWedge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame

theorem GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame.wedge_rows {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (z : Fin n → V) :
    exteriorPower.ιMulti K n (fun i => ∑ j, M i j • z j) = M.det • exteriorPower.ιMulti K n z := by sorry
