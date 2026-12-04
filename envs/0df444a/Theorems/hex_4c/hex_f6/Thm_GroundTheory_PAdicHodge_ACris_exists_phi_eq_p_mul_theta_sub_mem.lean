-- Prove2me | Theorems.hex_4c.hex_f6.Thm_GroundTheory_PAdicHodge_ACris_exists_phi_eq_p_mul_theta_sub_mem
-- name    : GroundTheory.PAdicHodge.ACris.exists_phi_eq_p_mul_theta_sub_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:58:59.199568+00:00
-- url     : https://prove2.me/theorems/4cf6d46e-d744-5822-b9b0-5097ae891ef2
-- title:
--   ACris: exists phi eq p mul theta sub mem
-- statement:
--   The ACris construction uses the exists phi eq p mul theta sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqSurj.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqSurj.lean#L38-L46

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

theorem GroundTheory.PAdicHodge.ACris.exists_phi_eq_p_mul_theta_sub_mem (c : 𝒪) :
    ∃ u : ACris ℂ_[p] p, phi ℂ_[p] p u = (p : ACris ℂ_[p] p) * u ∧
      theta ℂ_[p] p u - (p : 𝒪) ^ 2 * c ∈ Ideal.span {(p : 𝒪) ^ 3} := by sorry
