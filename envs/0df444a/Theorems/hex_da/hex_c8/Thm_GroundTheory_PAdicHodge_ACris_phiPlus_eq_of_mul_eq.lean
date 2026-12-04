-- Prove2me | Theorems.hex_da.hex_c8.Thm_GroundTheory_PAdicHodge_ACris_phiPlus_eq_of_mul_eq
-- name    : GroundTheory.PAdicHodge.ACris.phiPlus_eq_of_mul_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:58:59.792796+00:00
-- url     : https://prove2.me/theorems/dac8e5df-a7f9-575d-99dd-cd3b8b7a21b1
-- title:
--   ACris: phi Plus eq of mul eq
-- statement:
--   The ACris construction uses the phi Plus eq of mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqSurj.lean#L95-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqSurj.lean#L95-L102

import Mathlib
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.phiPlus_eq_of_mul_eq {y : (BCrisPlus ℂ_[p] p)} {a : ACris ℂ_[p] p} {k m : ℕ}
    (hy : y * (p : (BCrisPlus ℂ_[p] p)) ^ k = algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) a)
    (ha : phi ℂ_[p] p a = (p : ACris ℂ_[p] p) ^ m * a) :
    phiPlus ℂ_[p] p y = (p : (BCrisPlus ℂ_[p] p)) ^ m * y := by sorry
