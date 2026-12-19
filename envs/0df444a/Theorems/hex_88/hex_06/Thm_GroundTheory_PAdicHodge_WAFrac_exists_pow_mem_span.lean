-- Prove2me | Theorems.hex_88.hex_06.Thm_GroundTheory_PAdicHodge_WAFrac_exists_pow_mem_span
-- name    : GroundTheory.PAdicHodge.WAFrac.exists_pow_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:17:51.887341+00:00
-- url     : https://prove2.me/theorems/8806efba-fca6-5914-a5bb-757e73ac7d21
-- title:
--   WAFrac: exists pow mem span
-- statement:
--   The WAFrac construction uses the exists pow mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracMain.lean#L275-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracMain.lean#L275-L311

import Mathlib
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Definitions.hex_08.hex_0b.Def_GroundTheory_PAdicHodge_ExistsFactorAnn
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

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
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {a b : BCrisPlus ℂ_[p] p}
  (hrel : ∀ σ : Gal(PadicAlgCl p/K), σ • a * b - a * σ • b =
    algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (kummerC hε hζ σ : ℚ_[p]) * periodTPlus hε * σ • b * b)
set_option maxHeartbeats 3200000
include hrel

theorem GroundTheory.PAdicHodge.WAFrac.exists_pow_mem_span [FiniteDimensional ℚ_[p] K] (hb : b ≠ 0) :
    ∀ l : List (𝓣).Pt, (∀ P ∈ l, ((inRad p (radRho (p := p)) : Set.Ioc (0 : ℝ) _) : ℝ) ≤ (𝓣).ptRad P.1 ∧
      (𝓣).ptRad P.1 ≤ (radRho (p := p) : ℝ)) →
      ∃ (m : ℕ) (c : AnnS (p := p)),
        (𝓣).toAnn (radRho (p := p)) (inRad p (radRho (p := p))) (tTildeExt p ε (radRho (p := p))) ^ m -
          c * (l.map fun P => (𝓣).ξAnn P.1).prod ∈ denIdealS a b
  := by sorry
