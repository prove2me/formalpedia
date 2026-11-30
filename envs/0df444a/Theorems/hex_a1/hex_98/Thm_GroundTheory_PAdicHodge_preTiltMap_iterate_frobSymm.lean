-- Prove2me | Theorems.hex_a1.hex_98.Thm_GroundTheory_PAdicHodge_preTiltMap_iterate_frobSymm
-- name    : GroundTheory.PAdicHodge.preTiltMap_iterate_frobSymm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:44.180622+00:00
-- url     : https://prove2.me/theorems/a1986229-1591-501c-963b-1e44229f0a29
-- title:
--   PAdic Hodge: pre Tilt Map iterate frob Symm
-- statement:
--   The PAdic Hodge construction uses the pre Tilt Map iterate frob Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRTGalois.lean#L106-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRTGalois.lean#L106-L114

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)

theorem GroundTheory.PAdicHodge.preTiltMap_iterate_frobSymm {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (σ : Gal(PadicAlgCl p/L)) (x : 𝒪♭) (n : ℕ) :
    preTiltMap p (galCp σ : ℂ_[p] →+* ℂ_[p]) (AInf.norm_galCp_toRingHom σ) (φi^[n] x) =
      φi^[n] (preTiltMap p (galCp σ : ℂ_[p] →+* ℂ_[p]) (AInf.norm_galCp_toRingHom σ) x) := by sorry
