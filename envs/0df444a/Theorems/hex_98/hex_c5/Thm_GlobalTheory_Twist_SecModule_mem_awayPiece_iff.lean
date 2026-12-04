-- Prove2me | Theorems.hex_98.hex_c5.Thm_GlobalTheory_Twist_SecModule_mem_awayPiece_iff
-- name    : GlobalTheory.Twist.SecModule.mem_awayPiece_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:33.9866+00:00
-- url     : https://prove2.me/theorems/98c542b2-fc1f-5be0-93db-bb3941c175c2
-- title:
--   Sec Module: mem away Piece iff
-- statement:
--   The Sec Module construction uses the mem away Piece iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/AwayEquivAwayFracEqIff.lean#L282-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/AwayEquivAwayFracEqIff.lean#L282-L293

import Mathlib
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_7b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AwayEquivAwayFracEqIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter DirectSum
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory
open GlobalTheory.Twist
variable {X : Scheme.{0}} {F : X.Modules} {L : LB X} {m n : ℤ}
variable {U V W : X.Opens}
open GlobalTheory.Twist.SecModule
variable [F.IsQuasicoherent] (hL : L.IsLB) (σ : LB.Sec (lbZPow L m))
  (hW : IsCompact (W : Set X)) (hW' : IsQuasiSeparated (W : Set X)) (h : V ≤ W)
  (hV : V = W ⊓ Out.nonzeroLocus σ)

theorem GlobalTheory.Twist.SecModule.mem_awayPiece_iff (z : LocalizedModule.Away (SecRing.of m σ) (SecModule F L W)) :
    z ∈ awayPiece F σ W n ↔ ∃ b : Γ(twistZ F L n, V), awayEquiv hL σ hW hW' h hV z = of n b := by sorry
