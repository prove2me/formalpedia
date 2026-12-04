-- Prove2me | Theorems.hex_b7.hex_2f.Thm_PositivityTheory_Rg_Sw_Glob_OpGenAH_hasTemperateGrowth_phase
-- name    : PositivityTheory.Rg.Sw.Glob.OpGenAH.hasTemperateGrowth_phase
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:38:49.622928+00:00
-- url     : https://prove2.me/theorems/b72f0d77-6037-516f-b6d8-5c8c90050a0b
-- title:
--   Op Gen AH: has Temperate Growth phase
-- statement:
--   The Op Gen AH construction uses the has Temperate Growth phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenA.lean#L105-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenA.lean#L105-L124

import Definitions.hex_e3.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenSt
import Definitions.hex_c1.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ContDiff
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.OpGenAH
variable {m n : ℕ}
local notation "EE" => (Fin m → Fin n → ℂ)

theorem PositivityTheory.Rg.Sw.Glob.OpGenAH.hasTemperateGrowth_phase (ε : Fin m → Bool) (t : ℝ) (b : Matrix (Fin n) (Fin n) ℂ) (hb : bᴴ = b) :
    (fun u : EE => Complex.exp (Complex.I * (t : ℂ) * (b * gramX ε u).trace)).HasTemperateGrowth := by sorry
