-- Prove2me | Theorems.hex_58.hex_e6.Thm_GroundTheory_PAdicHodge_EigenWitt_galFlat_eq_pow
-- name    : GroundTheory.PAdicHodge.EigenWitt.galFlat_eq_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:46:40.734773+00:00
-- url     : https://prove2.me/theorems/58e66d2c-f76b-5f51-bbc4-20fefdc23d5c
-- title:
--   Eigen Witt: gal Flat eq pow
-- statement:
--   The Eigen Witt construction uses the gal Flat eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L82-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L82-L104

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

theorem GroundTheory.PAdicHodge.EigenWitt.galFlat_eq_pow {σ : Gal(PadicAlgCl p/K)} {n a : ℕ} (hn : 0 < n) (ha : 0 < a)
    (hσ : ∀ ζ : PadicAlgCl p, ζ ^ (p ^ n - 1) = 1 → σ ζ = ζ ^ a) {x : 𝒪♭} (hx : x ^ p ^ n = x) :
    galFlat σ x = x ^ a := by sorry
