-- Prove2me | Theorems.hex_b1.hex_46.Thm_GroundTheory_PAdicHodge_EigenWitt_eq_of_untiltC_eq
-- name    : GroundTheory.PAdicHodge.EigenWitt.eq_of_untiltC_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:51:26.872158+00:00
-- url     : https://prove2.me/theorems/b146c3a1-281d-5d17-ad6d-09c80de4db2f
-- title:
--   Eigen Witt: eq of untilt C eq
-- statement:
--   The Eigen Witt construction uses the eq of untilt C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L49-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L49-L80

import Mathlib
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_28.hex_50.Def_GroundTheory_PAdicHodge_UnramifiedACris
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_b9.hex_42.Def_GroundTheory_LocalFields_WeilGroupDefs
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial GroundTheory.LocalField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.EigenWitt.eq_of_untiltC_eq {x y : 𝒪♭} {n : ℕ} (hn : 0 < n) (hx : x ^ p ^ n = x) (hy : y ^ p ^ n = y)
    (h : untiltC x = untiltC y) : x = y := by sorry
