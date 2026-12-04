-- Prove2me | Theorems.hex_81.hex_a4.Thm_GlobalTheory_Twist_SecModule_pow_smul_awayEquiv
-- name    : GlobalTheory.Twist.SecModule.pow_smul_awayEquiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:35:19.742955+00:00
-- url     : https://prove2.me/theorems/81a415ce-0c48-56ce-b936-5f94287377b5
-- title:
--   Sec Module: pow smul away Equiv
-- statement:
--   The Sec Module construction uses the pow smul away Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/AwayEquivAwayFracEqIff.lean#L269-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/AwayEquivAwayFracEqIff.lean#L269-L273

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

theorem GlobalTheory.Twist.SecModule.pow_smul_awayEquiv (k : ℕ) (y : SecModule F L W) :
    SecRing.of m σ ^ k • awayEquiv hL σ hW hW' h hV (awayFrac _ _ k y) = res F L h y := by sorry
