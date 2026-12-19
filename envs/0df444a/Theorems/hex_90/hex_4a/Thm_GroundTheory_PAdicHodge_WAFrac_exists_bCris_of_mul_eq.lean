-- Prove2me | Theorems.hex_90.hex_4a.Thm_GroundTheory_PAdicHodge_WAFrac_exists_bCris_of_mul_eq
-- name    : GroundTheory.PAdicHodge.WAFrac.exists_bCris_of_mul_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:10:38.901412+00:00
-- url     : https://prove2.me/theorems/904aafa5-23c1-576d-8d78-1c6ae47fc867
-- title:
--   WAFrac: exists b Cris of mul eq
-- statement:
--   The WAFrac construction uses the exists b Cris of mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFinal.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFinal.lean#L71-L82

import Mathlib
import Definitions.hex_d8.hex_c9.Def_GroundTheory_PAdicHodge_WAFracLemmaO
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Definitions.hex_1d.hex_75.Def_GroundTheory_PAdicHodge_WAFracAlg
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 3200000
include hε hζ

theorem GroundTheory.PAdicHodge.WAFrac.exists_bCris_of_mul_eq {a b β : BCrisPlus ℂ_[p] p} (hb : b ≠ 0) {m : ℕ}
    (hβ : β * b = periodTPlus hε ^ m * a) (c : Gal(PadicAlgCl p/K) → ℚ_[p])
    (hrel : ∀ σ : Gal(PadicAlgCl p/K), σ • a * b - a * σ • b =
      algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (c σ) * periodTPlus hε * σ • b * b) :
    ∃ u : BCris hε, ∀ σ : Gal(PadicAlgCl p/K),
      galB hε σ u - u = algebraMap ℚ_[p] (BCris hε) (c σ) * periodTCris hε := by sorry
