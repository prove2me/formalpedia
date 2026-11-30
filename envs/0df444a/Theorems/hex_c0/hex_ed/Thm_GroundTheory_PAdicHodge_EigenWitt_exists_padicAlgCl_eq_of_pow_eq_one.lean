-- Prove2me | Theorems.hex_c0.hex_ed.Thm_GroundTheory_PAdicHodge_EigenWitt_exists_padicAlgCl_eq_of_pow_eq_one
-- name    : GroundTheory.PAdicHodge.EigenWitt.exists_padicAlgCl_eq_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:54:06.866936+00:00
-- url     : https://prove2.me/theorems/c0ed34f0-9a17-4b86-a95f-1e27e5710351
-- title:
--   Eigen Witt: exists padic Alg Cl eq of pow eq one
-- statement:
--   The Eigen Witt construction uses the exists padic Alg Cl eq of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L21-L36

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

theorem GroundTheory.PAdicHodge.EigenWitt.exists_padicAlgCl_eq_of_pow_eq_one {z : ℂ_[p]} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    ∃ ζ : PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] ζ = z ∧ ζ ^ m = 1 := by sorry
