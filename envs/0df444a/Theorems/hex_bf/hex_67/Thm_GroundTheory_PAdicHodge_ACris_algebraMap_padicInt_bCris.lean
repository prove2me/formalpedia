-- Prove2me | Theorems.hex_bf.hex_67.Thm_GroundTheory_PAdicHodge_ACris_algebraMap_padicInt_bCris
-- name    : GroundTheory.PAdicHodge.ACris.algebraMap_padicInt_bCris
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:34:42.585126+00:00
-- url     : https://prove2.me/theorems/bf67cce1-fed1-5a98-aa33-cd09cd95f87c
-- title:
--   ACris: algebra Map padic Int b Cris
-- statement:
--   The ACris construction uses the algebra Map padic Int b Cris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerBCris.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerBCris.lean#L24-L31

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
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
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.algebraMap_padicInt_bCris {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) (a : ℤ_[p]) :
    algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p)
      (algebraMap (AInf ℂ_[p] p) (ACris ℂ_[p] p) (IsPerfectoidField.padicIntToWitt p a))) =
      algebraMap ℚ_[p] (BCris hε) (a : ℚ_[p]) := by sorry
