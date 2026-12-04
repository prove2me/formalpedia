-- Prove2me | Theorems.hex_5e.hex_7a.Thm_GroundTheory_PAdicHodge_ACris_exists_iotaB_eq_uBdR_add
-- name    : GroundTheory.PAdicHodge.ACris.exists_iotaB_eq_uBdR_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:09:08.941123+00:00
-- url     : https://prove2.me/theorems/5e7a58bf-7b71-5d9b-b2fe-b47afd2b416e
-- title:
--   ACris: exists iota B eq u Bd R add
-- statement:
--   The ACris construction uses the exists iota B eq u Bd R add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L87-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L87-L116

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 16000000

theorem GroundTheory.PAdicHodge.ACris.exists_iotaB_eq_uBdR_add [FiniteDimensional ℚ_[p] K] {ε : 𝒪♭}
    (hε : PreTilt.untilt ε = 1) (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1)
    {u : BCris hε}
    (hu : ∀ σ : Gal(PadicAlgCl p/K), galB hε σ u - u =
      algebraMap ℚ_[p] (BCris hε) (kummerC hε hζ σ : ℚ_[p]) * periodTCris hε) :
    ∃ k : K, iotaB hε hζ u = algebraMap 𝔹 𝔹dR (uBdR p + algClToBdR p k) := by sorry
