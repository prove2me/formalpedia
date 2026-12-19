-- Prove2me | Theorems.hex_c7.hex_b7.Thm_GroundTheory_PAdicHodge_WAFrac_galPlus_eq_of_tildeMap
-- name    : GroundTheory.PAdicHodge.WAFrac.galPlus_eq_of_tildeMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:08:31.804557+00:00
-- url     : https://prove2.me/theorems/c7b7aa50-cc0d-5538-9cf2-cd04ab04bbc2
-- title:
--   WAFrac: gal Plus eq of tilde Map
-- statement:
--   The WAFrac construction uses the gal Plus eq of tilde Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracLemmaO.lean#L128-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracLemmaO.lean#L128-L142

import Mathlib
import Definitions.hex_a3.hex_9b.Def_GroundTheory_PAdicHodge_WAFracBridge
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_34.hex_72.Def_GroundTheory_PAdicHodge_WAFracNorm
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_d8.hex_c9.Def_GroundTheory_PAdicHodge_WAFracLemmaO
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
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.WAFrac.galPlus_eq_of_tildeMap {z : (𝓣).RobbaTilde} {b : BCrisPlus ℂ_[p] p}
    (hι : ∀ (ρ : Set.Ioo (0 : ℝ) 1) (hρ : (p : ℝ)⁻¹ < ρ) (w : (𝓣).RobbaExt ρ),
      (𝓣).ofRad ρ w = z → iotaPlus ℂ_[p] p b = iota p hρ w)
    (hz : ∃ w : (𝓣).RobbaExt (rhoMid p), (𝓣).ofRad (rhoMid p) w = z)
    (σ : Gal(PadicAlgCl p/K)) {q : ℚ_[p]} (hq : (galIso σ).tildeMap z = padicToTilde p q * z) :
    σ • b = algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q * b := by sorry
